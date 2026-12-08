import ThakurOuterCalibration
namespace MZV.ThakurGauss
open Thakur CutoffRing Carlitz FieldMoments FiniteFieldAverage CarlitzSubspace Joint
open CarlitzInterpolation CarlitzInterpolationAmbient CarlitzCanonical ValueAlgebra CarlitzResidues
open PacketCoefficients Packets GeneralGrowth BinaryFactors
variable {E:Type u} [CutoffRing E]

def weightHead (q:Nat) (c:Nat→E) (k:Nat):E:=
  if k=0 then 1 else degreeSum (fun i=>if _h:0<q^i ∧ q^i≤k then c i*weightHead q c (k-q^i) else 0) (k+1)
termination_by k
decreasing_by omega

theorem weights_residue (y:E) (q k:Nat):weightHead q (residueGAt y q) k=residueHeadAt y q k:=by
  induction k using Nat.strongRecOn with
  | ind k ih=>rw [weightHead,residueHeadAt];split
              · rfl
              · apply degree_eq;intro i _;split
                · rename_i v;rw [ih _ (by omega)]
                · rfl

theorem weight_words {q:Nat} (hq:1<q) (c:Nat→E) (H t k:Nat) (tk:k≤t) (kh:k<H) :
    weightHead q c k=trace (wordTable q H t k) (wordValue c) := by
  induction t generalizing k with
  | zero=>rw [show k=0 by omega,weightHead,if_pos rfl,wordTable,if_pos rfl];exact (add_zero _).symm
  | succ t ih=>
    rw [wordTable,show ∀(u v:List (List Nat)),trace (u++v) (wordValue c)=trace u (wordValue c)+trace v (wordValue c) from by
      intro u v;induction u with
      | nil=>rw [List.nil_append,show trace ([]:List (List Nat)) (wordValue c)=0 from rfl,zero_add]
      | cons a u ih'=>change _+trace (u++v) _=(_+trace u _)+trace v _;rw [ih',add_assoc],blocks_sum,weightHead]
    by_cases e:k=0
    · subst k;rw [if_pos rfl,if_pos rfl]
      have z (i:Nat):¬q^i≤0:=by have:=Nat.pow_pos (n:=i) (show 0<q by omega);omega
      simp only [if_neg (z _),ds_zero,add_zero];exact (add_zero _).symm
    · rw [if_neg e,if_neg e,show trace ([]:List (List Nat)) (wordValue c)=0 from rfl,zero_add]
      let f:=fun i=>if q^i≤k then c i*trace (wordTable q H t (k-q^i)) (wordValue c) else 0
      have pad (n:Nat) (le:k+1≤n):degreeSum f n=degreeSum f (k+1):=by
        induction n with
        | zero=>omega
        | succ n ih'=>by_cases v:n+1=k+1
                      · rw [v]
                      · have hi:n<q^n:=Nat.lt_pow_self hq
                        rw [degreeSum,show f n=0 from if_neg (by omega),add_zero,ih' (by omega)]
      change _=degreeSum f H;rw [pad H (by omega)];apply degree_eq;intro i _
      have pos:=Nat.pow_pos (n:=i) (show 0<q by omega)
      by_cases cap:q^i≤k
      · rw [dif_pos ⟨pos,cap⟩];dsimp only [f];rw [if_pos cap,ih _ (by omega) (by omega)]
      · rw [dif_neg (by omega)];exact (if_neg cap).symm

private theorem word_scale (q:Nat) (v:E) (c:Nat→E) (w:List Nat):
    wordValue (fun i=>powK v (q^i)*c i) w=powK v (total (fun i=>q^i) w)*wordValue c w:=by
  letI : Std.Associative (fun a b:E=>a*b):=⟨mul_assoc⟩
  letI : Std.Commutative (fun a b:E=>a*b):=⟨mul_comm⟩
  induction w with
  | nil=>change 1=1*1;rw [one_mul]
  | cons i w ih=>rw [wordValue,ih,total,FieldMoments.pow_add,wordValue];ac_rfl

theorem weight_scale {q:Nat} (hq:1<q) (v:E) (c:Nat→E) (k:Nat):
    weightHead q (fun i=>powK v (q^i)*c i) k=powK v k*weightHead q c k:=by
  rw [weight_words hq _ (k+1) k k (by omega) (by omega),weight_words hq _ (k+1) k k (by omega) (by omega),←trace_mul]
  apply trace_congr;intro w hw;rw [word_scale,(mem_table hq hw).1]

theorem model_word_trace {q:Nat} (fr:Frobenius (Series (Series E)) q) (b W:Nat→Series E) (d N t k:Nat)
    (ok:k≤N) (tk:k≤t):
    (outerModel q d (N+1) t b W (X 1)).coeff k=
      trace (symWords q d k) (wordValue (modelCoeff q d N b W)):=by
  let c:=modelCoeff q d N b W
  have eq:linear q (fun i=>constants.cast (c i)) (X 1) (d+N+1)=
      linear q (fun i=>constants.cast (W i)) (kernel q (fun i=>constants.cast (b i)) d (X 1)) (N+1):=by
    dsimp only [c];simp only [map_model];exact model_expansion fr _ _ _ _ _
  rw [outerModel,←eq,geometric_words,←weight_words fr.size _ _ _ _ tk (by omega)]
  exact weight_words fr.size _ _ _ _ (Nat.le_refl _) (by omega)

theorem origin_word_trace {q:Nat} (hq:1<q) (W:Nat→Series E) (N t k:Nat)
    (ok:k<N) (tk:k≤t):
    (outerOrigin q N t W (X 1)).coeff k=weightHead q (fun i=>(W i).coeff 0) k:=by
  rw [outerOrigin,geometric_words,←weight_words hq _ _ _ _ tk ok]

end MZV.ThakurGauss
