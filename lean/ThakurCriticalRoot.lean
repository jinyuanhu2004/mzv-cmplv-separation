import ThakurCriticalUnique
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open MZV.Carlitz.Analytic (Bounded bounded_X bounded_mul)
open CarlitzCanonical.Polynomial (Poly)
variable {S : Type u} [CutoffRing S]

def lin (a : S) : Poly S := Polynomial.consts.cast a-Polynomial.Z

def HasRoot (P : Poly S) (a : S) (m : Nat) : Prop := ∃T : Poly S,P=powK (lin a) m*T

theorem lin_series (a : S) : (lin a).val=nodeFactor 1 a := by
  change (@Polynomial.incl S _).cast (Polynomial.consts.cast a-Polynomial.Z)=_
  rw [map_sub];rfl

theorem lin_eval (a t : S) : (Polynomial.evaluate t).cast (lin a)=a-t := by
  unfold lin;rw [map_sub,Polynomial.eval_const,Polynomial.eval_Z]

private def tl (P : Series S) : Series S := ⟨fun i=>P.coeff (i+1)⟩

private theorem decom (P : Series S) : P=Lift (P.coeff 0)+X 1*tl P := by
  apply Series.ext;funext i
  change P.coeff i=(Lift (P.coeff 0)).coeff i+(X 1*tl P).coeff i
  rw [monomial_mul_coeff]
  cases i with
  | zero=>rw [if_neg (by omega),add_zero];rfl
  | succ i=>rw [if_pos (by omega),Nat.add_sub_cancel,one_mul];exact (zero_add _).symm

private theorem division (a : S) (P : Poly S) {b : Nat} (bp : Bounded P.val b) :
    ∃T : Poly S,P=Polynomial.consts.cast ((Polynomial.evaluate a).cast P)+lin a*T := by
  let C:ScalarMap S (Poly S):=Polynomial.consts
  let Z:Poly S:=Polynomial.Z
  let E:=Polynomial.evaluate a
  letI : Std.Associative (fun x y : Poly S=>x+y) := ⟨add_assoc⟩
  letI : Std.Commutative (fun x y : Poly S=>x+y) := ⟨add_comm⟩
  letI : Std.Associative (fun x y : Poly S=>x*y) := ⟨mul_assoc⟩
  letI : Std.Commutative (fun x y : Poly S=>x*y) := ⟨mul_comm⟩
  induction b generalizing P with
  | zero =>
    have sing : P=C.cast (P.val.coeff 0) := by
      apply Subtype.ext;apply Series.ext;funext i
      cases i with
      | zero=>rfl
      | succ i=>exact bp _ (by omega)
    refine ⟨0,?_⟩
    change P=C.cast (E.cast P)+lin a*0
    rw [sing,Polynomial.eval_const,mul_zero,add_zero]
  | succ b ih =>
    let tail:Poly S:=⟨tl P.val,b,fun i hi=>bp (i+1) (by omega)⟩
    have split : P=C.cast (P.val.coeff 0)+Z*tail:=Subtype.ext (decom _)
    obtain ⟨T,rep⟩:=ih tail (fun i hi=>bp (i+1) (by omega))
    let r:=C.cast (E.cast tail)
    refine ⟨Z*T-r,?_⟩
    change P=C.cast (E.cast P)+lin a*(Z*T-r)
    rw [split,E.add,E.mul,Polynomial.eval_const,Polynomial.eval_Z,C.add,C.mul]
    change _=C.cast _+(C.cast a*r)+(C.cast a-Z)*(Z*T-r)
    calc
      C.cast _+Z*tail = C.cast _+Z*(r+(C.cast a-Z)*T) := by rw [show tail=r+(C.cast a-Z)*T from rep]
      _ = _ := by
        rw [mul_add,mul_sub,sub_mul (C.cast a) Z r,sub_eq_add_neg (C.cast a*r) (Z*r)]
        have neg : -(C.cast a*r+ -(Z*r))=Z*r+ -(C.cast a*r) := by
          symm;apply neg_unique
          calc _ = (Z*r+ -(Z*r))+(C.cast a*r+ -(C.cast a*r)) := by ac_rfl
               _ = _ := by rw [add_neg,add_neg,add_zero]
        rw [sub_eq_add_neg _ (C.cast a*r+ -(Z*r)),neg]
        calc _ = (C.cast (P.val.coeff 0)+Z*r+Z*((C.cast a-Z)*T))+(C.cast a*r+ -(C.cast a*r)) := by rw [add_neg,add_zero,add_assoc]
             _ = _ := by ac_rfl

theorem divide_root (a : S) (P : Poly S) (h : (Polynomial.evaluate a).cast P=0) :
    ∃T : Poly S,P=lin a*T := by
  obtain ⟨d,bd⟩:=P.property;obtain ⟨T,rep⟩:=division a P bd
  rw [h,Polynomial.consts.zero,zero_add] at rep;exact ⟨T,rep⟩

theorem root_nonzero (one : (1:S)≠0) (a : S) : lin a≠0 := by
  intro eq
  have x:=congrArg (fun P : Poly S=>P.val.coeff 1) eq
  change (lin a).val.coeff 1=0 at x
  rw [lin_series] at x
  change (0:S)-1=0 at x
  rw [sub_eq_add_neg,zero_add] at x
  exact one (by have y:=congrArg Neg.neg x;simpa [negneg,neg_zero] using y)

theorem poly_domain (hd : DomainLaw S) : DomainLaw (Poly S) := by
  intro a b na nb z
  have eq:=congrArg (fun t:Poly S=>t.val) z
  exact FieldFrobenius.series_domain hd a.val b.val (fun h=>na (Subtype.ext h)) (fun h=>nb (Subtype.ext h)) eq

theorem exists_root_order (a : S) (P : Poly S) (nz : P≠0) :
    ∃m,∃T : Poly S,P=powK (lin a) m*T ∧ (Polynomial.evaluate a).cast T≠0 := by
  obtain ⟨b,bd⟩:=P.property
  induction b generalizing P with
  | zero =>
    have sing : P=Polynomial.consts.cast (P.val.coeff 0) := by
      apply Subtype.ext;apply Series.ext;funext i;cases i with
      | zero=>rfl
      | succ i=>exact bd _ (by omega)
    have ne : (Polynomial.evaluate a).cast P≠0 := by
      intro z;rw [sing,Polynomial.eval_const] at z
      exact nz (sing.trans ((congrArg Polynomial.consts.cast z).trans Polynomial.consts.zero))
    exact ⟨0,P,(one_mul _).symm,ne⟩
  | succ b ih =>
    by_cases z : (Polynomial.evaluate a).cast P=0
    · obtain ⟨T,e⟩:=divide_root a P z
      have tn : T≠0:=fun x=>nz (by rw [e,x,mul_zero])
      have low : Bounded T.val b := drop_degree (by decide : 0<1) a T.property (by rw [e] at bd;change Bounded ((lin a).val*T.val) (b+1) at bd;rwa [lin_series] at bd)
      obtain ⟨u,V,div,n⟩:=ih T tn low
      exact ⟨u+1,V,by rw [e,div,powK,mul_assoc],n⟩
    · exact ⟨0,P,(one_mul _).symm,z⟩

end MZV.ThakurGauss
