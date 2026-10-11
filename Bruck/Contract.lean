module

public import Bruck.Main

@[expose] public section

namespace Bruck.Loop
universe u

/-- Nine ordinary loop/Bol/AIP equations supply every algebraic field in
`Loop`; cancellation is derived here rather than supplied as extra data.
The inner-group hypothesis is separately and exactly `AIM`. -/
def ofEquations {Q : Type u} (mul : Q → Q → Q) (one : Q) (inv : Q → Q) (rd : Q → Q → Q)
    (h1 : ∀ x, mul one x=x) (h2 : ∀ x, mul x one=x)
    (h3 : ∀ x, mul x (inv x)=one) (h4 : ∀ x, mul (inv x) x=one)
    (h5 : ∀ x y, inv (mul x y)=mul (inv x) (inv y))
    (h6 : ∀ x y, mul (inv x) (mul x y)=y)
    (h7 : ∀ x y, rd (mul x y) y=x) (h8 : ∀ x y, mul (rd x y) y=x)
    (h9 : ∀ x y z, mul x (mul y (mul x z))=mul (mul x (mul y x)) z) : Loop Q where
  mul := mul
  one := one
  inv := inv
  rd := rd
  one_mul := h1
  mul_one := h2
  mul_inv := h3
  inv_mul := h4
  aip := h5
  rd_mul := h7
  mul_rd := h8
  bol := h9
  left_cancel := by
    intro x y z h
    have hh := congrArg (fun t => mul (inv x) t) h
    change mul (inv x) (mul x y)=mul (inv x) (mul x z) at hh
    simpa only [h6] using hh
  right_cancel := by
    intro x y z h
    have hh := congrArg (fun t => rd t x) h
    change rd (mul y x) x=rd (mul z x) x at hh
    simpa only [h7] using hh

/-- Unfolded full-inner-group hypothesis and explicit abelian quotient conclusion. -/
theorem exact_contract {Q : Type u} [Loop Q]
    (h : ∀ p q : Perm Q, InMlt p → p 1=1 → InMlt q → q 1=1 → p*q=q*p) :
    AbelianGroupLaws (CenterQuotient Q) :=
  bruck_aim_class_at_most_two (fun p q hp hq => h p q hp.1 hp.2 hq.1 hq.2)

#print axioms exact_contract
#print exact_contract
#print Loop
#print AIM
#print InMlt
#print Central
#print NilpotencyClassAtMostTwo
#print ofEquations

end Bruck.Loop
