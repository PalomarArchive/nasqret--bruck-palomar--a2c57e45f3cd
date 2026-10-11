module

public import Bruck.Loop

@[expose] public section

set_option linter.unusedSimpArgs false

namespace Bruck.Loop
universe u
variable {Q : Type u} [Loop Q]

/-- The Bol--AIP square identity; this precedes inner automorphicity. -/
theorem bruck_square (u v : Q) : u*((v*v)*u) = (u*v)*(u*v) := by
  have hs (x : Q) : (x*x)*x⁻¹=x :=
    (left_alt x x⁻¹).trans ((congrArg (fun t => x*t) (mul_inv x)).trans (mul_one x))
  have hi : u*(u*v)⁻¹=v⁻¹ :=
    (congrArg (fun t => u*t) (aip u v)).trans (lip' u v⁻¹)
  apply right_cancel (x := (u*v)⁻¹)
  calc
    (u*((v*v)*u)) * (u*v)⁻¹ = u*((v*v)*(u*(u*v)⁻¹)) := (bol _ _ _).symm
    _ = u*((v*v)*v⁻¹) := congrArg (fun t => u*((v*v)*t)) hi
    _ = u*v := congrArg (fun t => u*t) (hs v)
    _ = ((u*v)*(u*v))*(u*v)⁻¹ := (hs (u*v)).symm
theorem translation_square (u v : Q) : L (u*v)*L (u*v) = L u*L v*L v*L u :=
  (L_square (u*v)).symm.trans ((congrArg L (bruck_square u v)).symm.trans
    ((L_bol u (v*v)).symm.trans (congrArg (fun p : Perm Q => L u*p*L u) (L_square v))))

/-- The square identity makes the reversed translation word the inverse inner map. -/
theorem lam_inverse_word (u v : Q) : (lam u v)⁻¹ = L v*L u*(L (u*v))⁻¹ := by
  apply Perm.ext; intro x
  have h := congrArg (fun p : Perm Q => (u*v)⁻¹ * p ((u*v)⁻¹*x))
    (translation_square u v)
  have ht : lam u v (v*(u*((u*v)⁻¹*x)))=x := by
    exact h.symm.trans ((lip (u*v) ((u*v)*((u*v)⁻¹*x))).trans (lip' (u*v) x))
  exact (congrArg (lam u v).invFun ht).symm.trans ((lam u v).left_inv _)

/-- An identity-fixing permutation that normalizes left translations is multiplicative. -/
theorem Auto.of_left_normalizer {p : Perm Q} (hp : p 1=1)
    (hn : ∀ x : Q, ∃ t, p*L x*p⁻¹=L t) : Auto p := by
  intro x y
  obtain ⟨t, ht⟩ := hn x
  have he (z : Q) : p (x*z)=t*p z :=
    (congrArg (fun w => p (x*w)) (p.left_inv z)).symm.trans
      (congrArg (fun q : Perm Q => q (p z)) ht)
  have hx : p x=t := (congrArg p (mul_one x)).symm.trans
    ((he 1).trans ((congrArg (fun w => t*w) hp).trans (mul_one t)))
  exact (he y).trans (congrArg (fun w => w*p y) hx.symm)

/-- Three Bol sandwiches prove inner automorphicity directly. -/
theorem lam_auto (u v : Q) : Auto (lam u v) :=
  Auto.of_left_normalizer (lam_one u v) fun x => by
  have h1 := congrArg (fun p : Perm Q => (L (u*v))⁻¹*(L u*p*L u)*(L (u*v))⁻¹)
    (L_bol v x)
  have h2 := congrArg (fun p : Perm Q => (L (u*v))⁻¹*p*(L (u*v))⁻¹)
    (L_bol u (v*(x*v)))
  have h3 : (L (u*v))⁻¹*L (u*((v*(x*v))*u))*(L (u*v))⁻¹ =
      L ((u*v)⁻¹*((u*((v*(x*v))*u))*(u*v)⁻¹)) :=
    Perm.ext (bol (u*v)⁻¹ (u*((v*(x*v))*u)))
  exact ⟨_, (congrArg (fun p : Perm Q => lam u v*L x*p)
    (lam_inverse_word u v)).trans (h1.trans (h2.trans h3))⟩

/-- Gyrocommutativity, proved from the square identity. -/
theorem gyrocomm (u v : Q) : lam u v (v*u) = u*v :=
  (congrArg (fun t => (u*v)⁻¹*(u*t)) (left_alt v u).symm).trans
    ((congrArg (fun t => (u*v)⁻¹*t) (bruck_square u v)).trans (lip (u*v) (u*v)))

end Bruck.Loop
