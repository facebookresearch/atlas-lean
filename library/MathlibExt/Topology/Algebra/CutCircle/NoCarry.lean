/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.CutCircle.Representatives
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-!
# Continuous readings cannot acquire a carry before the input wraps
-/

public noncomputable section
open Set Function Filter Topology
open Topology.IrrationalTorus (turn equal_turn)
namespace Topology.CutCircle

local notation "W" => Ico (0 : ℝ) 1
open scoped unitInterval
variable (f : UnitAddCircle →+ UnitAddCircle)

@[expose]
def value (t : ℝ) : ℝ := coord (f (turn t))
lemma value_mem (t : ℝ) : value f t ∈ W := coord_mem _
lemma value_zero : value f 0 = 0 := by change coord (f 0) = 0; rw [map_zero, read_zero]
lemma turn_value (t : ℝ) : turn (value f t) = f (turn t) := turn_coord _

private lemma dilate_cont (h : Continuous[cut, cut] f) {t : ℝ} (ht : t ∈ W) :
    Continuous (fun s : I => value f (s.val * t)) := by
  let v (s : I) : W := ⟨s.val * t, mul_nonneg s.property.1 ht.1,
    (mul_le_of_le_one_left ht.1 s.property.2).trans_lt ht.2⟩
  exact ((endo_test f).mp h).comp ((continuous_subtype_val.mul continuous_const).subtype_mk
    (fun s => (v s).property))

/-- **Before an input wraps, a cut-continuous endomorphism preserves the real sum without a carry.**
Give the period-one circle, on both sides, the topology induced by the representative in
$[0,1)$. Let $f$ be an additive endomorphism continuous for it and, for real $t$, let
$H(t)\in[0,1)$ be the representative of $f([t])$. If $u,v\ge0$ and $u+v<1$, then
$H(u+v)=H(u)+H(v)$ in $\mathbb R$.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§27x, Problem 27.9x, printed p. 147, for the half-open interval model and its question about
the group topology. The result here is derived. -/
theorem no_carry (h : Continuous[cut, cut] f) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v < 1) :
    value f (u + v) = value f u + value f v := by
  let d (s : I) := value f (s.val * (u + v)) - (value f (s.val * u) + value f (s.val * v))
  have integer (s : I) : d s ∈ AddSubgroup.zmultiples (1: ℝ) := by
    have e : turn (value f (s.val * (u + v))) =
        turn (value f (s.val * u) + value f (s.val * v)) := by
      change turn (value f _) = turn (value f _) + turn (value f _)
      rw [turn_value, turn_value, turn_value, mul_add]
      exact f.map_add (turn (s.val * u)) (turn (s.val * v))
    obtain ⟨n, hn⟩ := equal_turn.mp e; exact ⟨n, by simpa only [zsmul_eq_mul, mul_one] using hn⟩
  let k (s : I) : AddSubgroup.zmultiples (1: ℝ) := ⟨d s, integer s⟩
  have c : Continuous k := ((dilate_cont f h ⟨by linarith, hs⟩).sub
    ((dilate_cont f h ⟨hu, by linarith⟩).add (dilate_cont f h ⟨hv, by linarith⟩))).subtype_mk _
  have eq := congrArg Subtype.val (TotallyDisconnectedSpace.eq_of_continuous k c 1 0)
  change d 1 = d 0 at eq
  simpa [d, value_zero, sub_eq_zero] using eq

lemma repeat_small (h : Continuous[cut, cut] f) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (lim : n * x < 1) :
    value f (n * x) = n * value f x := by
  induction n with
  | zero => simp [value_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at lim ⊢
    rw [no_carry f h (mul_nonneg (by positivity) hx) hx lim, ih (by linarith), add_mul, one_mul]

end Topology.CutCircle
