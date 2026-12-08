import ThakurGaussSlopes

namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open ValueAlgebra CarlitzInterpolationAmbient
variable {K : Type u} [CutoffRing K]
variable (one : (1:K)≠0) (hd : DomainLaw K)
local instance : CutoffRing (Coefficient one hd) := ambientRing one hd

theorem mono_initial {c : K} (nc : c≠0) (n : Nat) : Initial (monomial n c) n c := by
  exact ⟨⟨fun k le=>if_neg (by omega),by intro z;exact nc ((if_pos rfl).symm.trans z)⟩,if_pos rfl⟩

theorem fracOrder_one : FractionOrder hd (1:Coefficient one hd) 0 :=
  ⟨1,1,seriesOne one,0,0,one_order one,one_order one,rfl,rfl⟩

theorem fracOrder_nonzero {v : Coefficient one hd} {n : Int} (h : FractionOrder hd v n) : v≠0 := by
  obtain ⟨a,b,nz,i,j,ha,_,rfl,_⟩ := h
  intro z
  have eq := (frac_zero_iff one hd a b nz).mp z
  exact ha.2 (congrArg (fun t : Series K=>t.coeff i) eq)

theorem fracOrder_exists {v : Coefficient one hd} (nv : v≠0) : ∃n,FractionOrder hd v n := by
  induction v using Quotient.inductionOn with
  | _ r =>
    have nz : r.num≠0 := fun z=>nv ((frac_zero_iff one hd _ _ r.nz).mpr z)
    obtain ⟨i,hi⟩ := exists_hasXOrder nz;obtain ⟨j,hj⟩ := exists_hasXOrder r.nz
    exact ⟨_,r.num,r.den,r.nz,i,j,hi,hj,rfl,rfl⟩

theorem fracOrder_mul {a b : Coefficient one hd} {m n : Int} (h : FractionOrder hd a m) (g : FractionOrder hd b n) :
    FractionOrder hd (a*b) (m+n) := by
  obtain ⟨A,B,nb,i,j,hi,hj,rfl,rfl⟩ := h
  obtain ⟨C,D,nd,k,l,hk,hl,rfl,rfl⟩ := g
  exact ⟨A*C,B*D,FieldFrobenius.series_domain hd _ _ nb nd,i+k,j+l,
    hasXOrder_mul hd hi hk,hasXOrder_mul hd hj hl,rfl,by omega⟩

theorem fracOrder_neg {a : Coefficient one hd} {n : Int} (v : FractionOrder hd a n) : FractionOrder hd (-a) n := by
  obtain ⟨A,B,nb,i,j,hi,hj,rfl,rfl⟩ := v
  exact ⟨-A,B,nb,i,j,(Initial.neg (Initial.mk hi rfl)).ord,hj,rfl,rfl⟩

theorem fracOrder_pow {a : Coefficient one hd} {n : Int} (v : FractionOrder hd a n) (k : Nat) :
    FractionOrder hd (powK (K:=Coefficient one hd) a k) (n*(k:Int)) := by
  induction k with
  | zero => simpa [powK] using fracOrder_one one hd
  | succ k ih =>
    have h := fracOrder_mul one hd v ih
    simpa [Int.mul_add,Int.add_comm,powK] using h

def Lower (one : (1:K)≠0) (hd : DomainLaw K) (z : Coefficient one hd) (n : Int) : Prop :=
  z=(0:Coefficient one hd) ∨ ∃v,FractionOrder hd z v ∧ n≤v

theorem Lower.mono {z : Coefficient one hd} {i j : Int} (h : Lower one hd z i) (le : j≤i) : Lower one hd z j := by
  rcases h with ze|⟨v,hv,vi⟩
  · exact Or.inl ze
  · exact Or.inr ⟨v,hv,by omega⟩

theorem Lower.mul {a b : Coefficient one hd} {i j : Int} (h : Lower one hd a i) (g : Lower one hd b j) :
    Lower one hd (a*b) (i+j) := by
  rcases h with z|⟨v,hv,vi⟩
  · rw [z,zero_mul];exact Or.inl rfl
  rcases g with z|⟨w,hw,wj⟩
  · rw [z,mul_zero];exact Or.inl rfl
  exact Or.inr ⟨v+w,fracOrder_mul one hd hv hw,by omega⟩

theorem Lower.neg {a : Coefficient one hd} {i : Int} (h : Lower one hd a i) : Lower one hd (-a) i := by
  rcases h with z|⟨v,h,le⟩
  · rw [z,neg_zero];exact Or.inl rfl
  · exact Or.inr ⟨v,fracOrder_neg one hd h,le⟩

theorem Lower.add {a b : Coefficient one hd} {i : Int} (h : Lower one hd a i) (g : Lower one hd b i) :
    Lower one hd (a+b) i := by
  rcases h with z|⟨v,hv,vi⟩
  · rw [z,zero_add];exact g
  rcases g with z|⟨w,hw,wj⟩
  · rw [z,add_zero];exact Or.inr ⟨_,hv,vi⟩
  obtain ⟨A,B,nb,l,j,ol,oj,rfl,rfl⟩ := hv
  obtain ⟨C,D,nd,k,m,ok,om,rfl,rfl⟩ := hw
  let num := A*D+C*B
  let den := B*D
  have nn : den≠0 := FieldFrobenius.series_domain hd _ _ nb nd
  change frac hd num den nn=(0:Coefficient one hd) ∨ _
  by_cases z : num=0
  · exact Or.inl ((frac_zero_iff one hd _ _ nn).mpr z)
  obtain ⟨u,ouc⟩ := exists_hasXOrder z
  apply Or.inr
  refine ⟨(u:Int)-(j+m:Nat),⟨num,den,nn,u,j+m,ouc,hasXOrder_mul hd oj om,rfl,rfl⟩,?_⟩
  by_cases high : i≤(u:Int)-(j+m:Nat)
  · exact high
  · have vl := (hasXOrder_mul hd ol om).1 u (by omega)
    have vr := (hasXOrder_mul hd ok oj).1 u (by omega)
    apply False.elim (ouc.2 _)
    change (A*D).coeff u+(C*B).coeff u=0;rw [vl,vr,add_zero]

theorem fracOrder_sub {a b : Coefficient one hd} {i j : Int}
    (va : FractionOrder hd a i) (vb : FractionOrder hd b j) (ij : i<j) : FractionOrder hd (a-b) i := by
  obtain ⟨A,B,nb,r,s,ar,bs,rfl,rfl⟩ := va
  obtain ⟨C,D,nd,t,u,ct,du,rfl,rfl⟩ := vb
  let num := A*D+(-C)*B
  let den := B*D
  have nden : den≠0 := FieldFrobenius.series_domain hd _ _ nb nd
  have neq := (Initial.neg (Initial.mk ct rfl)).ord
  have high := hasXOrder_mul hd neq bs
  have low := hasXOrder_mul hd ar du
  have src : HasXOrder num (r+u) := hasXOrder_add_of_zero_through low (fun i hi=>high.1 _ (by omega))
  exact ⟨num,den,nden,r+u,s+u,src,hasXOrder_mul hd bs du,rfl,by omega⟩

theorem theta_order : FractionOrder hd (theta one hd) (-1) :=
  ⟨1,CarlitzSubspace.X 1,(fun h=>(mono_initial one 1).ord.2 (congrArg (fun t : Series K=>t.coeff 1) h)),
    0,1,one_order one,(mono_initial one 1).ord,rfl,rfl⟩

theorem node_order (q j : Nat) : FractionOrder hd (iterate (R:=Coefficient one hd) q (theta one hd) j) (-(q^j:Nat)) := by
  rw [iterate_power];simpa using fracOrder_pow one hd (theta_order one hd) (q^j)

theorem bracket_order {q : Nat} (hq : 1<q) (j : Nat) :
    FractionOrder hd (bracket (R:=Coefficient one hd) q (theta one hd) (j+1)) (-(q^(j+1):Nat)) := by
  have mul := Nat.pow_le_pow_right (by omega : 0<q) (show 1≤j+1 by omega)
  have ql : 1<q^(j+1) := Nat.lt_of_lt_of_le hq (by simpa using mul)
  exact fracOrder_sub one hd (node_order one hd q (j+1)) (theta_order one hd) (by omega)

theorem invnode_order {q : Nat} (hq : 1<q) (j : Nat) :
    FractionOrder hd ((nodes one hd hq).inv j) (q^(j+1):Nat) := by
  let N := nodes one hd hq
  have unit := N.unit j
  have nz : N.inv j≠0 := by
    intro e;rw [e,mul_zero] at unit
    exact fracOrder_nonzero one hd (fracOrder_one one hd) unit.symm
  obtain ⟨u,hu⟩ := fracOrder_exists one hd nz
  have order := fracOrder_mul one hd (bracket_order one hd hq j) hu
  change FractionOrder hd (bracket q N.t (j+1)*N.inv j) _ at order
  rw [unit] at order
  have same := order_unique order (fracOrder_one one hd)
  have eq : u=(q^(j+1):Nat) := by omega
  exact eq ▸ hu

theorem invD_order {q : Nat} (hq : 1<q) (i : Nat) :
    FractionOrder hd (CarlitzInterpolation.invD (R:=Coefficient one hd) (nodes one hd hq) i) (i*q^i:Nat) := by
  induction i with
  | zero => simpa [CarlitzInterpolation.invD] using fracOrder_one one hd
  | succ i ih =>
    have h := fracOrder_mul one hd (invnode_order one hd hq i) (fracOrder_pow one hd ih q)
    change FractionOrder hd _ _ at h
    have eq : (q^(i+1):Nat)+(i*q^i)*q=(i+1)*q^(i+1) := by
      rw [Nat.succ_mul,Nat.pow_succ,Nat.mul_assoc];omega
    have eqI := congrArg Int.ofNat eq
    change (↑(q^(i+1)) + ↑(i*q^i*q) : Int) = ↑((i+1)*q^(i+1)) at eqI
    rw [←eqI,Int.natCast_mul (i*q^i) q];exact h

end MZV.ThakurGauss
