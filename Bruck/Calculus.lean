module

public import Bruck.Displacement

@[expose] public section

set_option linter.unusedSimpArgs false
namespace Bruck.Loop
universe u
variable {Q : Type u} [Loop Q]

/-- The right-translation cocycle equation. -/
def RightCocycle (f : Q → Q) : Prop :=
  ∀ x y z, f (x*y)*(z*y)=((f x*z)*y)*f y

/-- The right-inner factorization gives the single displacement cocycle. -/
theorem disp_right_cocycle_of_central {alpha : Perm Q}
    (hc : CentralInner alpha) (ha : InnerAuto alpha) : RightCocycle (disp alpha) := fun x y z =>
  (disp_unreversed_cocycle_of_central hc ha x y z).trans
    (displacement_commutant_of_central hc ha y ((disp alpha x*z)*y))

/-- Optional auxiliary: AIP and LIP give right inverse cancellation when the
first factor commutes. The main route obtains its image-restricted law directly. -/
theorem commutant_rip {c : Q} (hc : InCommutant c) (y : Q) :
    (c*y⁻¹)*y=c := by
  have h : (c*y⁻¹)⁻¹*c=y := (hc _).symm.trans
    ((congrArg (fun t => c*t)
      ((aip c y⁻¹).trans (congrArg (fun t => c⁻¹*t) (inv_inv y)))).trans (lip' c y))
  exact left_cancel ((lip (c*y⁻¹) y).trans h.symm)

/-- Multiplicativity is the second conclusion of the unreversed cocycle calculus. -/
theorem disp_mul_of_central {alpha : Perm Q}
    (hc : CentralInner alpha) (ha : InnerAuto alpha) (x y : Q) :
    disp alpha (x*y)=disp alpha x*disp alpha y :=
  (unreversed_cocycle_calculus (disp_unreversed_cocycle_of_central hc ha)).2 x y

/-- The pointwise Bol translation-product lemma. -/
theorem commutant_right_product_apply {a b : Q} (ha : InCommutant a)
    (hab : ∀ z, (z*a)*b=(z*b)*a) (x : Q) : x*(a*b)=(x*a)*b := by
  apply left_cancel (x := a)
  calc
    a*(x*(a*b)) = (a*(x*a))*b := bol a x b
    _ = ((x*a)*a)*b := congrArg (fun z => z*b) (ha (x*a))
    _ = ((x*a)*b)*a := hab (x*a)
    _ = a*((x*a)*b) := (ha _).symm


/-- A commutant right factor is right alternative, by the product lemma. -/
theorem commutant_right_alt {a b : Q} (hb : InCommutant b) :
    (a*b)*b=a*(b*b) :=
  (commutant_right_product_apply hb (fun _ => rfl) a).symm

/-- A square-zero value makes a right cocycle exact and centralizes its input. -/
theorem cocycle_rigidity {f : Q → Q} (hf : Endo f) (hc : ∀ x, InCommutant (f x))
    (hr : RightCocycle f) (x y : Q) (hy : f (f y)=1) :
    (∀ z, f (x*y)*z=f x*(f y*z)) ∧ (∀ z, f x*(z*y)=(f x*z)*y) := by
  have hs (z : Q) : (z*f y)*f x=(z*f x)*f y := by
    have h := hr x (f y) z
    simpa only [hf.map_mul, hy, mul_one, hc x z, hc x (z*f y)] using h
  have hp (z : Q) : f (x*y)*z=(f x*z)*f y := by
    exact (hc (x*y) z).trans
      ((congrArg (fun t => z*t) (hf x y)).trans
        ((commutant_right_product_apply (hc x) (fun t => (hs t).symm) z).trans
          (congrArg (fun t => t*f y) (hc x z).symm)))
  refine ⟨?_, ?_⟩
  · intro z
    calc
      f (x*y)*z = (f x*z)*f y := hp z
      _ = (z*f y)*f x := by rw [hc x z]; exact (hs z).symm
      _ = f x*(f y*z) := by rw [← hc x (z*f y), ← hc y z]
  · intro z
    exact right_cancel ((hp (z*y)).symm.trans (hr x y z))

theorem disp_right_cocycle (haim : AIM (Q := Q)) {alpha : Perm Q}
    (ha : InnerAuto alpha) : RightCocycle (disp alpha) :=
  disp_right_cocycle_of_central (haim.centralInner ha.inner) ha

/-- The cocycle calculus gives multiplicativity under the original AIM hypothesis. -/
theorem disp_mul (haim : AIM (Q := Q)) {alpha : Perm Q}
    (ha : InnerAuto alpha) (x y : Q) : disp alpha (x*y)=disp alpha x*disp alpha y :=
  disp_mul_of_central (haim.centralInner ha.inner) ha x y

end Bruck.Loop
