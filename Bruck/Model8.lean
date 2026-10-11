module

public import Bruck.Main

@[expose] public section

/-! Kernel-reduced semantic guard: the Bruck axiom class admits a genuinely
nonassociative and noncommutative loop. No native_decide or external oracle. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Bruck.Model8
def mul (x y : Fin 8) : Fin 8 :=
  match x.val, y.val with
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, 2 => 2
  | 0, 3 => 3
  | 0, 4 => 4
  | 0, 5 => 5
  | 0, 6 => 6
  | 0, 7 => 7
  | 1, 0 => 1
  | 1, 1 => 0
  | 1, 2 => 7
  | 1, 3 => 6
  | 1, 4 => 5
  | 1, 5 => 4
  | 1, 6 => 3
  | 1, 7 => 2
  | 2, 0 => 2
  | 2, 1 => 3
  | 2, 2 => 0
  | 2, 3 => 1
  | 2, 4 => 6
  | 2, 5 => 7
  | 2, 6 => 4
  | 2, 7 => 5
  | 3, 0 => 3
  | 3, 1 => 6
  | 3, 2 => 5
  | 3, 3 => 0
  | 3, 4 => 7
  | 3, 5 => 2
  | 3, 6 => 1
  | 3, 7 => 4
  | 4, 0 => 4
  | 4, 1 => 5
  | 4, 2 => 6
  | 4, 3 => 7
  | 4, 4 => 0
  | 4, 5 => 1
  | 4, 6 => 2
  | 4, 7 => 3
  | 5, 0 => 5
  | 5, 1 => 4
  | 5, 2 => 3
  | 5, 3 => 2
  | 5, 4 => 1
  | 5, 5 => 0
  | 5, 6 => 7
  | 5, 7 => 6
  | 6, 0 => 6
  | 6, 1 => 7
  | 6, 2 => 4
  | 6, 3 => 5
  | 6, 4 => 2
  | 6, 5 => 3
  | 6, 6 => 0
  | 6, 7 => 1
  | 7, 0 => 7
  | 7, 1 => 2
  | 7, 2 => 1
  | 7, 3 => 4
  | 7, 4 => 3
  | 7, 5 => 6
  | 7, 6 => 5
  | 7, 7 => 0
  | _, _ => 0

def rd (x y : Fin 8) : Fin 8 :=
  match x.val, y.val with
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, 2 => 2
  | 0, 3 => 3
  | 0, 4 => 4
  | 0, 5 => 5
  | 0, 6 => 6
  | 0, 7 => 7
  | 1, 0 => 1
  | 1, 1 => 0
  | 1, 2 => 7
  | 1, 3 => 2
  | 1, 4 => 5
  | 1, 5 => 4
  | 1, 6 => 3
  | 1, 7 => 6
  | 2, 0 => 2
  | 2, 1 => 7
  | 2, 2 => 0
  | 2, 3 => 5
  | 2, 4 => 6
  | 2, 5 => 3
  | 2, 6 => 4
  | 2, 7 => 1
  | 3, 0 => 3
  | 3, 1 => 2
  | 3, 2 => 5
  | 3, 3 => 0
  | 3, 4 => 7
  | 3, 5 => 6
  | 3, 6 => 1
  | 3, 7 => 4
  | 4, 0 => 4
  | 4, 1 => 5
  | 4, 2 => 6
  | 4, 3 => 7
  | 4, 4 => 0
  | 4, 5 => 1
  | 4, 6 => 2
  | 4, 7 => 3
  | 5, 0 => 5
  | 5, 1 => 4
  | 5, 2 => 3
  | 5, 3 => 6
  | 5, 4 => 1
  | 5, 5 => 0
  | 5, 6 => 7
  | 5, 7 => 2
  | 6, 0 => 6
  | 6, 1 => 3
  | 6, 2 => 4
  | 6, 3 => 1
  | 6, 4 => 2
  | 6, 5 => 7
  | 6, 6 => 0
  | 6, 7 => 5
  | 7, 0 => 7
  | 7, 1 => 6
  | 7, 2 => 1
  | 7, 3 => 4
  | 7, 4 => 3
  | 7, 5 => 2
  | 7, 6 => 5
  | 7, 7 => 0
  | _, _ => 0

instance modelLoop : Loop (Fin 8) where
  mul := mul
  one := 0
  inv := id
  rd := rd
  one_mul := by decide
  mul_one := by decide
  mul_inv := by decide
  inv_mul := by decide
  left_cancel := by decide
  right_cancel := by decide
  rd_mul := by decide
  mul_rd := by decide
  bol := by decide
  aip := by decide

example : modelLoop.toMul.mul 1 2 ≠ modelLoop.toMul.mul 2 1 := by decide
example : modelLoop.toMul.mul (modelLoop.toMul.mul 1 2) 1 ≠ modelLoop.toMul.mul 1 (modelLoop.toMul.mul 2 1) := by decide

/-! The complete AIM hypothesis is checked through the four two-element
fibers of the map `x ↦ x mod 4`. Every multiplication-group element induces
a Klein-four translation on those fibers. An inner mapping fixes each
fiber, and permutations of a two-element fiber commute. Thus the proof
covers arbitrary products and inverses of both kinds of translations;
it does not merely check a selected list of inner generators. -/

private def fiber (x : Fin 8) : Fin 4 :=
  ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩

private def add4 (a b : Fin 4) : Fin 4 :=
  match a.val, b.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0
  | _, _ => 0

private theorem add4_zero_left : ∀ a, add4 0 a = a := by decide
private theorem add4_zero_right : ∀ a, add4 a 0 = a := by decide
private theorem add4_comm : ∀ a b, add4 a b = add4 b a := by decide
private theorem add4_assoc : ∀ a b c, add4 a (add4 b c) = add4 (add4 a b) c := by decide
private theorem add4_cancel : ∀ a b, add4 a (add4 a b) = b := by decide
private theorem fiber_mul : ∀ x y, fiber (mul x y) = add4 (fiber x) (fiber y) := by decide

/-- Every element of the full multiplication group induces a translation
of the four fibers. The inverse case uses the actual permutation inverse. -/
private theorem mlt_fiber_translation {p : Perm (Fin 8)} (hp : Loop.InMlt p) :
    ∃ a : Fin 4, ∀ x, fiber (p x) = add4 a (fiber x) := by
  induction hp with
  | one => exact ⟨0, fun x => (add4_zero_left (fiber x)).symm⟩
  | left x => exact ⟨fiber x, fun y => fiber_mul x y⟩
  | right x => exact ⟨fiber x, fun y => (fiber_mul y x).trans (add4_comm _ _)⟩
  | @mul p q hp hq ihp ihq =>
    obtain ⟨a, ha⟩ := ihp
    obtain ⟨b, hb⟩ := ihq
    refine ⟨add4 a b, fun x => ?_⟩
    exact (ha (q x)).trans ((congrArg (add4 a) (hb x)).trans (add4_assoc _ _ _))
  | @inv p hp ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨a, fun x => ?_⟩
    have h : fiber x = add4 a (fiber (p.invFun x)) := by
      simpa only [p.right_inv] using ha (p.invFun x)
    exact (add4_cancel a (fiber (p.invFun x))).symm.trans (congrArg (add4 a) h.symm)

private theorem inner_preserves_fiber {p : Perm (Fin 8)} (hp : Loop.Inner p) :
    ∀ x, fiber (p x) = fiber x := by
  obtain ⟨a, ha⟩ := mlt_fiber_translation hp.1
  have hf : p (0 : Fin 8) = 0 := hp.2
  have hz : (0 : Fin 4) = add4 a 0 := by
    change fiber (0 : Fin 8) = add4 a (fiber (0 : Fin 8))
    have h := ha 0
    rw [hf] at h
    exact h
  have ha0 : a = 0 := (add4_zero_right a).symm.trans hz.symm
  intro x
  exact (ha x).trans ((congrArg (fun b => add4 b (fiber x)) ha0).trans (add4_zero_left _))

private def mate (x : Fin 8) : Fin 8 :=
  match x.val with
  | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 7
  | 4 => 0 | 5 => 1 | 6 => 2 | 7 => 3
  | _ => 0

private theorem fiber_mate : ∀ x, fiber (mate x) = fiber x := by decide
private theorem mate_ne : ∀ x, mate x ≠ x := by decide
private theorem fiber_pair : ∀ x y, fiber y = fiber x → y = x ∨ y = mate x := by decide
private theorem fiber_mate_unique :
    ∀ x a b, fiber a = fiber x → fiber b = fiber x → a ≠ b → b = mate a := by decide

private theorem map_mate (p : Perm (Fin 8)) (hp : ∀ x, fiber (p x) = fiber x) (x : Fin 8) :
    p (mate x) = mate (p x) := by
  apply fiber_mate_unique x (p x) (p (mate x)) (hp x) ((hp (mate x)).trans (fiber_mate x))
  intro h
  have he : x = mate x :=
    (p.left_inv x).symm.trans ((congrArg p.invFun h).trans (p.left_inv (mate x)))
  exact mate_ne x he.symm

private theorem fiber_preserving_commute (p q : Perm (Fin 8))
    (hp : ∀ x, fiber (p x) = fiber x) (hq : ∀ x, fiber (q x) = fiber x) :
    Perm.Commute p q := by
  apply Perm.ext
  intro x
  change p (q x) = q (p x)
  have hpm := map_mate p hp x
  have hqm := map_mate q hq x
  rcases fiber_pair x (p x) (hp x) with hpx | hpx <;>
    rcases fiber_pair x (q x) (hq x) with hqx | hqx <;>
    simp only [hpx, hqx, hpm, hqm]

/-- The nonassociative, noncommutative model satisfies the full AIM hypothesis. -/
theorem model8_aim : Loop.AIM (Q := Fin 8) := by
  intro p q hp hq
  exact fiber_preserving_commute p q (inner_preserves_fiber hp) (inner_preserves_fiber hq)

/-- The general theorem applies to this concrete nonassociative model. -/
theorem model8_class_at_most_two : Loop.NilpotencyClassAtMostTwo (Fin 8) :=
  Loop.bruck_aim_class_at_most_two model8_aim

/-- All elements are self-inverse, yet global right inverse cancellation fails. -/
theorem global_rip_fails : mul (mul 1 3) 3 ≠ (1 : Fin 8) := by decide

/-- The twist at table label 1 swaps labels 2 and 6 and fixes the other labels. -/
def twistOne : Perm (Fin 8) := (Loop.L (1 : Fin 8))⁻¹ * Loop.R 1

theorem twistOne_inner : Loop.Inner twistOne :=
  ⟨.mul (.inv (.left 1)) (.right 1), by decide⟩

/-- Full AIM does not say that every inner mapping is an automorphism. -/
theorem twistOne_not_auto : ¬ Loop.Auto twistOne := by
  intro h
  have he : twistOne (mul 1 2) ≠ mul (twistOne 1) (twistOne 2) := by decide
  exact he (h 1 2)

#print axioms Bruck.Model8.modelLoop
#print axioms Bruck.Model8.model8_aim
#print axioms Bruck.Model8.model8_class_at_most_two
#print axioms Bruck.Model8.global_rip_fails
#print axioms Bruck.Model8.twistOne_inner
#print axioms Bruck.Model8.twistOne_not_auto
end Bruck.Model8
