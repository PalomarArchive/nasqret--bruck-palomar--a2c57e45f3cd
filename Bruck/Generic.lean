module

public import Std

@[expose] public section

namespace Bruck
universe u

/-- The cocycle calculus uses LIP, AIP and the ordinary loop inverse and
cancellation laws. No Bol identity or translation group is assumed. -/
theorem cocycle_calculus {Q : Type u} [Mul Q] [One Q] [Inv Q]
    (one_mul : ∀ x : Q, 1*x=x) (mul_one : ∀ x : Q, x*1=x)
    (mul_inv : ∀ x : Q, x*x⁻¹=1) (inv_mul : ∀ x : Q, x⁻¹*x=1)
    (right_cancel : ∀ {x y z : Q}, y*x=z*x → y=z)
    (lip : ∀ x y : Q, x⁻¹*(x*y)=y)
    (aip : ∀ x y : Q, (x*y)⁻¹=x⁻¹*y⁻¹)
    {f : Q → Q} (hr : ∀ x y z, f (x*y)*(z*y)=f y*((f x*z)*y)) :
    f 1=1 ∧ (∀ x y, f x*y=y*f x) ∧ (∀ x y, f (x*y)=f x*f y) := by
  have left_cancel {x y z : Q} (h : x*y=x*z) : y=z :=
    (lip x y).symm.trans ((congrArg (fun t => x⁻¹*t) h).trans (lip x z))
  have inv_inv (x : Q) : (x⁻¹)⁻¹=x :=
    left_cancel ((mul_inv x⁻¹).trans (inv_mul x).symm)
  have lip' (x y : Q) : x*(x⁻¹*y)=y := by
    simpa only [inv_inv] using lip x⁻¹ y
  have h0 (x y : Q) : f (x*y)*y=f y*(f x*y) :=
    (congrArg (fun t => f (x*y)*t) (one_mul y)).symm.trans
      ((hr x y 1).trans (congrArg (fun t => f y*(t*y)) (mul_one (f x))))
  have h1 : f 1=1 := by
    apply left_cancel (x := f 1)
    have h : f 1*(f 1*1)=f 1 := (h0 1 1).symm.trans
      ((mul_one (f (1*1))).trans (congrArg f (one_mul (1 : Q))))
    exact ((congrArg (fun t => f 1*t) (mul_one (f 1))).symm.trans h).trans
      (mul_one (f 1)).symm
  have hu (y : Q) : f (y⁻¹*y)=1 := (congrArg f (inv_mul y)).trans h1
  have hi (y : Q) : f y⁻¹=(f y)⁻¹ := by
    apply right_cancel (x := y)
    have h : f y*(f y⁻¹*y)=y := (h0 y⁻¹ y).symm.trans
      ((congrArg (fun t => t*y) (hu y)).trans (one_mul y))
    exact (lip (f y) (f y⁻¹*y)).symm.trans (congrArg (fun t => (f y)⁻¹*t) h)
  have hs (y z : Q) : f y*(z*y)=(f y*z)*y := by
    have hi' : f y⁻¹*(f y*z)=z :=
      (congrArg (fun t => t*(f y*z)) (hi y)).trans (lip (f y) z)
    have h := (hr y⁻¹ y (f y*z)).trans
      (congrArg (fun t => f y*(t*y)) hi')
    exact (h.symm.trans (congrArg (fun t => t*((f y*z)*y)) (hu y))).trans (one_mul _)
  have hm (x y : Q) : f (x*y)=f y*f x :=
    right_cancel ((h0 x y).trans (hs y (f x)))
  have hrip (x y : Q) : (f x*y)*y⁻¹=f x := by
    have hh : f ((x*y)*y⁻¹)=f x := (hm (x*y) y⁻¹).trans
      ((congrArg (fun t => t*f (x*y)) (hi y)).trans
        ((congrArg (fun t => (f y)⁻¹*t) (hm x y)).trans (lip (f y) (f x))))
    have hk : f y⁻¹*(f (x*y)*y)=f x*y :=
      (congrArg (fun t => t*(f (x*y)*y)) (hi y)).trans
        ((congrArg (fun t => (f y)⁻¹*t) (h0 x y)).trans (lip (f y) (f x*y)))
    exact (congrArg (fun t => t*y⁻¹) hk).symm.trans
      ((hs y⁻¹ (f (x*y)*y)).symm.trans
        ((hr (x*y) y⁻¹ y).symm.trans
          ((congrArg (fun t => t*(y*y⁻¹)) hh).trans
            ((congrArg (fun t => f x*t) (mul_inv y)).trans (mul_one (f x))))))
  have hc (x y : Q) : f x*y=y*f x := by
    have hi' : ((f x)⁻¹*y⁻¹)⁻¹=f x*y :=
      (aip (f x)⁻¹ y⁻¹).trans
        ((congrArg (fun t => t*(y⁻¹)⁻¹) (inv_inv (f x))).trans
          (congrArg (fun t => f x*t) (inv_inv y)))
    have h : y⁻¹*(f x*y)=f x :=
      (congrArg (fun t => t*(f x*y)) (lip' (f x) y⁻¹)).symm.trans
        ((congrArg (fun t => (f x*((f x)⁻¹*y⁻¹))*t) hi').symm.trans
          (hrip x ((f x)⁻¹*y⁻¹)))
    exact (lip' y (f x*y)).symm.trans (congrArg (fun t => y*t) h)
  exact ⟨h1, hc, fun x y => (hm x y).trans (hc y (f x))⟩


/-- Commutant plus left nucleus supplies the other two nuclei in a left Bol
structure with left cancellation. No inverse law or Bruck AIP is assumed. -/
theorem bol_nuclei_of_commutant_left {Q : Type u} [Mul Q]
    (left_cancel : ∀ {x y z : Q}, x*y=x*z → y=z)
    (bol : ∀ x y z : Q, x*(y*(x*z))=(x*(y*x))*z)
    {c : Q} (hc : ∀ x, c*x=x*c) (hl : ∀ x y, (c*x)*y=c*(x*y)) :
    (∀ x y, (x*c)*y=x*(c*y)) ∧ (∀ x y, (x*y)*c=x*(y*c)) := by
  have hm (x y : Q) : (x*c)*y=x*(c*y) :=
    (left_cancel ((bol c x y).trans (hl (x*c) y))).symm
  refine ⟨hm, ?_⟩
  intro x y
  exact (hc (x*y)).symm.trans ((hl x y).symm.trans
    ((congrArg (fun z => z*y) (hc x)).trans
      ((hm x y).trans (congrArg (fun z => x*z) (hc y)))))

end Bruck
