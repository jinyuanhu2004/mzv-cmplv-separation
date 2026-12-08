import ThakurBinaryWitnessPlace
namespace MZV.ThakurVisibility.BinaryPole.Quartic
open Thakur CutoffRing Carlitz Carlitz.Analytic FieldMoments FiniteFieldAverage BinaryPrime
variable {K:Type u} [CutoffRing K]
set_option maxRecDepth 4096
private local instance {S:Type w} [CutoffRing S] : Std.Associative (fun x y:S=>x*y):=⟨mul_assoc⟩
private local instance {S:Type w} [CutoffRing S] : Std.Commutative (fun x y:S=>x*y):=⟨mul_comm⟩
private local instance {S:Type w} [CutoffRing S] : Std.Associative (fun x y:S=>x+y):=⟨add_assoc⟩
private local instance {S:Type w} [CutoffRing S] : Std.Commutative (fun x y:S=>x+y):=⟨add_comm⟩

def Low (N:Nat) (S T:Series K) : Prop:=∀i,i<N→S.coeff i=T.coeff i
omit [CutoffRing K] in
theorem Low.refl (S:Series K) (N:Nat) : Low N S S:=fun _ _=>rfl
omit [CutoffRing K] in
theorem Low.symm {N:Nat} {S T:Series K} (h:Low N S T): Low N T S:=fun i hi=>(h i hi).symm
omit [CutoffRing K] in
theorem Low.trans {N:Nat} {S T U:Series K} (h:Low N S T) (h':Low N T U):Low N S U:=fun i hi=>(h i hi).trans (h' i hi)
omit [CutoffRing K] in
theorem Low.mono {N M:Nat} {S T:Series K} (h:Low N S T) (le:M≤N):Low M S T:=fun i hi=>h i (by omega)
theorem Low.mul {N:Nat} {S T U V:Series K} (h:Low N S T) (h':Low N U V):Low N (S*U) (T*V):=by
  intro i hi
  calc _=(S*V).coeff i:=Jets.coefficient_mul_agree _ _ _ i (fun j hj=>h' j (by omega))
       _=_:=by rw [mul_comm S,mul_comm T];exact Jets.coefficient_mul_agree _ _ _ i (fun j hj=>h j (by omega))

def B (n:Nat) : Series K:=1+X n
def geometric (n:Nat) : Nat→Series K
  | 0=>1
  | k+1=>geometric n k+X ((k+1)*n)

private theorem chs' (ch:(1:K)+1=0) : (1:Series K)+1=0:=by
  change (CarlitzSubspace.constants.cast 1+CarlitzSubspace.constants.cast 1:Series K)=0
  rw [←CarlitzSubspace.constants.add,ch,CarlitzSubspace.constants.zero]

theorem geometric_unit (ch:(1:K)+1=0) (n k:Nat) :
    B n*geometric (K:=K) n k=B ((k+1)*n):=by
  induction k with
  | zero=>simp only [geometric,mul_one,Nat.zero_add,Nat.one_mul]
  | succ k ih=>
    change B n*(geometric n k+X ((k+1)*n))=_
    rw [mul_add,ih];simp only [B,add_mul,one_mul,←X_add]
    change (1+X ((k+1)*n))+(X ((k+1)*n)+X (n+(k+1)*n))=1+X ((k+1+1)*n)
    rw [←add_assoc,add_assoc 1,twice (chs' ch),add_zero,Nat.add_mul (k+1) 1 n,Nat.one_mul,Nat.add_comm n ((k+1)*n)]

theorem B_low {n N:Nat} (ge:N≤n):Low N (B (K:=K) n) 1:=by
  intro i hi
  change (1:Series K).coeff i+(if i=n then 1 else 0)=_
  rw [if_neg (by omega),add_zero]

abbrev Block:=Nat×Nat
def exp (M:Nat) (a:Block):=a.1*M+a.2
def poly (M:Nat) : List Block→Series K
  | []=>0
  | a::t=>X (exp M a)+poly M t

def times (a b:List Block):List Block:=a.flatMap (fun i=>b.map (fun j=>(i.1+j.1,i.2+j.2)))
private theorem poly_append (M:Nat) (a b:List Block) : poly (K:=K) M (a++b)=poly M a+poly M b:=by
  induction a with
  | nil=>exact (zero_add _).symm
  | cons x a ih=>simp only [List.cons_append,poly,ih,add_assoc]

private theorem poly_map (M:Nat) (a:Block) (b:List Block) :
    poly (K:=K) M (b.map (fun j=>(a.1+j.1,a.2+j.2)))=X (exp M a)*poly M b:=by
  induction b with
  | nil=>exact (mul_zero _).symm
  | cons x b ih=>
    simp only [List.map_cons,poly,ih,mul_add,←X_add]
    congr 2;dsimp only [exp];rw [Nat.add_mul];omega

theorem poly_times (M:Nat) (a b:List Block) : poly (K:=K) M (times a b)=poly M a*poly M b:=by
  induction a with
  | nil=>exact (zero_mul _).symm
  | cons x a ih=>change poly M (_++times a b)=(X (exp M x)+poly M a)*poly M b
                 rw [poly_append,poly_map,ih,add_mul]

def geomBlocks (a:Block) (k:Nat):=(List.range (k+1)).map (fun i=>(i*a.1,i*a.2))
theorem poly_geom (M:Nat) (a:Block) (k:Nat):poly (K:=K) M (geomBlocks a k)=geometric (exp M a) k:=by
  induction k with
  | zero=>change X ((0*a.1)*M+(0*a.2))+0=(1:Series K);simp only [Nat.zero_mul,Nat.add_zero,add_zero];rfl
  | succ k ih=>
    have ex:geomBlocks a (k+1)=geomBlocks a k++[((k+1)*a.1,(k+1)*a.2)]:=by
      simp [geomBlocks,List.range_succ (n:=k+1)]
    rw [ex,poly_append,ih,poly,poly,add_zero,geometric]
    congr 2;dsimp only [exp];rw [Nat.mul_add,Nat.mul_assoc]

def numeratorBlocks:List Block:=[(0,0),(0,2),(4,3),(4,4),(4,5),(4,7)]
def blocks:List Block:=times (times (times (geomBlocks (1,0) 6) (geomBlocks (2,1) 3)) (geomBlocks (4,3) 1)) numeratorBlocks

private theorem hit (M S:Nat) (small:S+8<M) (C:Series K) (cap:Bounded C S) (oneC:C.coeff 0=1)
    (a:Block) (aIn:a∈blocks) : (X (exp M a)*C).coeff (6*M)=if a=(6,0) then 1 else 0:=by
  have cert:∀a∈blocks,a.1<6→a.2≤8:=by decide
  by_cases e:a=(6,0)
  · subst a;simp only [exp,Nat.add_zero,Xcoeff,if_pos (Nat.le_refl _),if_pos rfl,Nat.sub_self,oneC,if_true]
  rw [if_neg e,Xcoeff];by_cases lo:a.1<6
  · have off:=cert a aIn lo
    have xm:=(Nat.mul_le_mul_right M (show a.1+1≤6 by omega))
    rw [Nat.add_mul,Nat.one_mul] at xm
    rw [if_pos (by dsimp [exp];omega)];apply cap;dsimp only [exp];omega
  · have hi:6*M<exp M a:=by
      by_cases eq:a.1=6
      · have no:a.2≠0:=fun z=>e (Prod.ext eq z);dsimp only [exp];rw [eq];omega
      · have xm:=Nat.mul_le_mul_right M (show 7≤a.1 by omega)
        dsimp only [exp];omega
    rw [if_neg (by omega)]

theorem sixth_witness (M S:Nat) (small:S+8<M) (C:Series K) (cap:Bounded C S) (oneC:C.coeff 0=1):
    (poly M blocks*C).coeff (6*M)=1:=by
  have sum (xs:List Block) (mem:∀a∈xs,a∈blocks) (unique:xs.count (6,0)≤1):
      (poly M xs*C).coeff (6*M)=if (6,0)∈xs then 1 else 0:=by
    induction xs with
    | nil=>rw [poly,zero_mul];rfl
    | cons x xs ih=>
      rw [poly,add_mul]
      change (X _*C).coeff (6*M)+(poly M xs*C).coeff (6*M)=_
      rw [hit M S small C cap oneC x (mem _ (by simp)),ih (fun a ha=>mem _ (by simp [ha])) (by
        by_cases eq:x=(6,0) <;> simp_all [List.count_cons])]
      by_cases h:x=(6,0)
      · subst x;have v:xs.count (6,0)=0:=by simpa [List.count_cons] using unique
        have no:(6,0)∉xs:=List.count_eq_zero.mp v
        simp [no,add_zero]
      · simp [h,Ne.symm h,zero_add]
  rw [sum blocks (fun _ h=>h) (by decide : blocks.count (6,0)≤1),if_pos (by decide : (6,0)∈blocks)]

def den (M:Nat) : Series K:=B M*B (2*M+1)*B (4*M+3)

theorem sixth_contradiction (one:(1:K)≠0) (ch:(1:K)+1=0) (M S:Nat) (small:S+8<M)
    (A C:Series K) (cap:Bounded C S) (unit:C.coeff 0=1) (degree:Bounded A (6*M-1))
    (eq:Low (6*M+1) (den M*A) (poly M numeratorBlocks*C)):False:=by
  let G:Series K:=geometric M 6*geometric (2*M+1) 3*geometric (4*M+3) 1
  have unde:Low (6*M+1) (G*den M) 1:=by
    change Low _ ((geometric M 6*geometric (2*M+1) 3*geometric (4*M+3) 1)*(B M*B (2*M+1)*B (4*M+3))) _
    rw [show (geometric M 6*geometric (2*M+1) 3*geometric (4*M+3) 1)*(B M*B (2*M+1)*B (4*M+3):Series K)=
      (B M*geometric M 6)*(B (2*M+1)*geometric (2*M+1) 3)*(B (4*M+3)*geometric (4*M+3) 1) by ac_rfl]
    rw [geometric_unit ch,geometric_unit ch,geometric_unit ch]
    have v:=(B_low (K:=K) (N:=6*M+1) (n:=7*M) (by omega)).mul
      (B_low (n:=4*(2*M+1)) (by omega)) |>.mul (B_low (n:=2*(4*M+3)) (by omega))
    simpa only [mul_one] using v
  have expr:poly (K:=K) M blocks=G*poly M numeratorBlocks:=by
    rw [blocks,poly_times,poly_times,poly_times,poly_geom,poly_geom,poly_geom]
    simp only [exp,Nat.one_mul,Nat.add_zero,G]
  have low:Low (6*M+1) A (poly M blocks*C):=by
    rw [expr,mul_assoc]
    have v:=(Low.refl G (6*M+1)).mul eq
    rw [←mul_assoc G (den M)] at v
    have step:=unde.mul (Low.refl A (6*M+1));rw [one_mul] at step
    exact step.symm.trans v
  have z:=low (6*M) (by omega)
  rw [degree _ (by omega),sixth_witness M S small C cap unit] at z
  exact one z.symm

end MZV.ThakurVisibility.BinaryPole.Quartic
