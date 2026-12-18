/-
Copyright (c) 2026 Katsutoshi Hashimoto

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

MIT License. This file is adapted from Katsutoshi Hashimoto's cap-set-flag-lean4
at commit 9aca1739840709fe9da9b51a40950cd1f8bd6851:
CapSetFlag/Basic.lean, CapSetFlag/HyperplaneIdentities.lean,
CapSetFlag/CodimTwoFlag.lean, CapSetFlag/GridSymmetry.lean,
CapSetFlag/ExactSmallCaps.lean, and CapSetFlag/ExactDim5.lean.

ATLAS retains only the dependency closure for dimension five, adjusts it to the
pinned toolchain, and connects it to Mathlib's progression-free sets and the
existing dimension-three and dimension-four bounds.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Additive.CapSetDimFour
import MathlibExt.Combinatorics.Additive.CapSetDimThree

/-!
# Largest cap set in dimension five

The upper bound uses Hashimoto's codimension-two affine-plane certificates.
A pair of independent functionals divides the cap into a three-by-three
array. The row constraints come from dimension-three and dimension-four caps.
For a hypothetical 46-point cap, integer weights on the cell counts give
incompatible bounds after summation over the arrays and the hyperplane pencils.
All finite checks here are reductions in Lean's kernel.

* Y. Edel, S. Ferret, I. Landjev, and L. Storme, *The classification of the
  largest caps in AG(5,3)*, J. Combin. Theory Ser. A 99 (2002), 95–110,
  Theorem 1.2, https://doi.org/10.1006/jcta.2002.3261.
* K. Hashimoto, *A Recursive Codimension-2 Affine-Plane Flag Hierarchy and
  Exact Integer Farkas Certificates for Cap Sets in AG(n,3)*, December 2026.
  Paper DOI: https://doi.org/10.5281/zenodo.24850387. The proof and certificate
  are from the [pinned Lean development](https://github.com/ramuza0113-sketch/cap-set-flag-lean4/tree/9aca1739840709fe9da9b51a40950cd1f8bd6851).
-/

namespace MathlibExt.Combinatorics.Additive.ThreeAPFreeValuesWanted
namespace CapSetDimFive

open Finset

-- Finite geometry and the connection to Mathlib’s progression-free sets.

private abbrev Point (n : ℕ) := Fin n → ZMod 3

private def IsCap {n : ℕ} (s : Finset (Point n)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z → x + y + z ≠ 0

private def LowerBound (n L : ℕ) : Prop :=
  ∃ s : Finset (Point n), IsCap s ∧ L ≤ s.card

private def UpperBound (n L : ℕ) : Prop :=
  ∀ s : Finset (Point n), IsCap s → s.card ≤ L

private lemma zmod3_add_self_three (a : ZMod 3) : a + a + a = 0 := by
  revert a; decide

private lemma zmod3_eq_of_two_add_eq_zero :
    ∀ a c : ZMod 3, a + a + c = 0 → c = a := by
  decide

private lemma point_add_self_three {n : ℕ} (x : Point n) : x + x + x = 0 := by
  funext i
  exact zmod3_add_self_three (x i)

private lemma point_eq_of_two_eq_sum_zero {n : ℕ} {x z : Point n} (h : x + x + z = 0) : z = x := by
  funext i
  exact zmod3_eq_of_two_add_eq_zero (x i) (z i) (congrFun h i)

private theorem cap_sum_three_eq_zero_iff {n : ℕ} {s : Finset (Point n)} (hs : IsCap s)
    {x y z : Point n} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) :
    x + y + z = 0 ↔ x = y ∧ y = z := by
  constructor
  · intro hsum
    by_cases hxy : x = y
    · subst hxy
      exact ⟨rfl, (point_eq_of_two_eq_sum_zero hsum).symm⟩
    · by_cases hxz : x = z
      · subst hxz
        have h' : x + x + y = 0 := by
          calc x + x + y = x + y + x := by funext i; simp only [Pi.add_apply]; ring
            _ = 0 := hsum
        exact absurd (point_eq_of_two_eq_sum_zero h').symm hxy
      · by_cases hyz : y = z
        · subst hyz
          have h' : y + y + x = 0 := by
            calc y + y + x = x + y + y := by funext i; simp only [Pi.add_apply]; ring
              _ = 0 := hsum
          exact absurd (point_eq_of_two_eq_sum_zero h') hxy
        · exact absurd hsum (hs x hx y hy z hz hxy hxz hyz)
  · rintro ⟨rfl, rfl⟩
    exact point_add_self_three x

private theorem isCap_iff_threeAPFree {n : ℕ} (s : Finset (Point n)) :
    IsCap s ↔ ThreeAPFree (s : Set (Point n)) := by
  constructor
  · intro hs x hx y hy z hz h
    have hzero : x + y + z = 0 := calc
      _ = (x + z) + y := by abel
      _ = y + y + y := by rw [h]
      _ = 0 := point_add_self_three y
    exact ((cap_sum_three_eq_zero_iff hs hx hy hz).mp hzero).1
  · intro hs x hx y hy z hz hxy _ _ h
    apply hxy (hs hx hy hz ?_)
    have hn : x + z = -y :=
      eq_neg_of_add_eq_zero_left (by simpa [add_assoc, add_left_comm, add_comm] using h)
    rw [hn]
    funext i
    exact (by decide : ∀ a : ZMod 3, -a = a + a) (y i)

private theorem card_zero_sum_triples_eq_card {n : ℕ} {s : Finset (Point n)} (hs : IsCap s) :
    ((s ×ˢ (s ×ˢ s)).filter (fun t => t.1 + t.2.1 + t.2.2 = 0)).card = s.card := by
  have h_eq : (s ×ˢ (s ×ˢ s)).filter (fun t => t.1 + t.2.1 + t.2.2 = 0) =
      s.image (fun x => (x, (x, x))) := by
    ext ⟨x, y, z⟩
    simp only [mem_filter, mem_product, mem_image]
    constructor
    · rintro ⟨⟨hx, hy, hz⟩, h0⟩
      obtain ⟨rfl, rfl⟩ := (cap_sum_three_eq_zero_iff hs hx hy hz).mp h0
      exact ⟨x, hx, rfl⟩
    · rintro ⟨w, hw, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, h23⟩
      rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
      exact ⟨⟨hw, hw, hw⟩, point_add_self_three w⟩
  rw [h_eq, card_image_of_injective]
  intro a b hab
  exact (Prod.mk.inj hab).1

private def phi3 (a0 a1 a2 : ℤ) : ℤ :=
  (2 * a0 - a1 - a2) * (2 * a1 - a0 - a2) * (2 * a2 - a0 - a1)

private theorem cubic_3ap_factorization (a0 a1 a2 : ℤ) :
    3 * (a0 ^ 3 + a1 ^ 3 + a2 ^ 3 + 6 * a0 * a1 * a2) - (a0 + a1 + a2) ^ 3 =
      phi3 a0 a1 a2 := by
  unfold phi3
  ring

private def crossCubic3x3 (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℤ) : ℤ :=
  c00 * (c10 * c20 + c11 * c22 + c12 * c21) +
  c01 * (c10 * c22 + c11 * c21 + c12 * c20) +
  c02 * (c10 * c21 + c11 * c20 + c12 * c22)

-- Sizes of hyperplane sections and their incidence counts.

private def dot {m : ℕ} (α x : Point m) : ZMod 3 :=
  ∑ i : Fin m, α i * x i

private def fiber {m : ℕ} (s : Finset (Point m)) (α : Point m) (t : ZMod 3) : Finset (Point m) :=
  s.filter (fun x => dot α x = t)

private def fiberZ {m : ℕ} (s : Finset (Point m)) (α : Point m) (t : ZMod 3) : ℤ :=
  (fiber s α t).card

private lemma dot_add_right {m : ℕ} (α x y : Point m) :
    dot α (x + y) = dot α x + dot α y := by
  simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]

private lemma dot_sub_right {m : ℕ} (α x y : Point m) :
    dot α (x - y) = dot α x - dot α y := by
  simp only [dot, Pi.sub_apply, mul_sub, sum_sub_distrib]

private lemma dot_zero_left {m : ℕ} (x : Point m) : dot 0 x = 0 := by
  simp [dot]

private lemma dot_zero_right {m : ℕ} (α : Point m) : dot α 0 = 0 := by
  simp [dot]

private lemma zmod3_mul_self_eq_one : ∀ c : ZMod 3, c ≠ 0 → c * c = 1 := by
  decide

private lemma zmod3_univ_eq : (univ : Finset (ZMod 3)) = {0, 1, 2} := by
  decide

private lemma sum_zmod3 {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    ∑ t : ZMod 3, f t = f 0 + f 1 + f 2 := by
  rw [zmod3_univ_eq]
  simp [show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
    show (1 : ZMod 3) ≠ 2 by decide, add_assoc]

private lemma exists_coord_ne_zero {m : ℕ} {v : Point m} (hv : v ≠ 0) :
    ∃ k : Fin m, v k ≠ 0 := by
  by_contra! h
  apply hv
  funext i
  exact h i

private theorem fiber_card_sum {m : ℕ} (s : Finset (Point m)) (α : Point m) :
    (fiber s α 0).card + (fiber s α 1).card + (fiber s α 2).card = s.card := by
  have h := sum_card_fiberwise_eq_card_filter s (univ : Finset (ZMod 3)) (fun x => dot α x)
  rw [sum_zmod3] at h
  simpa [fiber] using h

private theorem fiberZ_sum {m : ℕ} (s : Finset (Point m)) (α : Point m) :
    fiberZ s α 0 + fiberZ s α 1 + fiberZ s α 2 = (s.card : ℤ) := by
  unfold fiberZ
  exact_mod_cast fiber_card_sum s α

private lemma point_eq_of_removeNth_of_dot {n : ℕ} {α x y : Point (n + 1)} {k : Fin (n + 1)}
    (hk : α k ≠ 0)
    (hrem : k.removeNth x = k.removeNth y)
    (hdot : dot α x = dot α y) : x = y := by
  have hsum_eq : ∑ j : Fin n, α (k.succAbove j) * x (k.succAbove j) =
      ∑ j : Fin n, α (k.succAbove j) * y (k.succAbove j) := by
    refine sum_congr rfl fun j _ => ?_
    have hj : x (k.succAbove j) = y (k.succAbove j) := congrFun hrem j
    rw [hj]
  have hd : α k * x k = α k * y k := by
    unfold dot at hdot
    rw [Fin.sum_univ_succAbove _ k, Fin.sum_univ_succAbove _ k, hsum_eq] at hdot
    exact add_right_cancel hdot
  have hxk : x k = y k := by
    calc x k = (α k * α k) * x k := by rw [zmod3_mul_self_eq_one (α k) hk, one_mul]
      _ = α k * (α k * x k) := by ring
      _ = α k * (α k * y k) := by rw [hd]
      _ = (α k * α k) * y k := by ring
      _ = y k := by rw [zmod3_mul_self_eq_one (α k) hk, one_mul]
  have hins : k.insertNth (x k) (k.removeNth x) = k.insertNth (y k) (k.removeNth y) := by
    rw [hxk, hrem]
  simpa [Fin.insertNth_self_removeNth] using hins

private theorem fiber_upperBound {n R : ℕ} (hu : UpperBound n R)
    {s : Finset (Point (n + 1))} (hs : IsCap s)
    {α : Point (n + 1)} (hα : α ≠ 0) (t : ZMod 3) :
    (fiber s α t).card ≤ R := by
  obtain ⟨k, hk⟩ := exists_coord_ne_zero hα
  let u := fiber s α t
  let proj : Point (n + 1) → Point n := k.removeNth
  have hinj : Set.InjOn proj u := by
    intro x hx y hy hxy
    have hx' := mem_filter.mp (show x ∈ u from hx)
    have hy' := mem_filter.mp (show y ∈ u from hy)
    exact point_eq_of_removeNth_of_dot hk hxy (hx'.2.trans hy'.2.symm)
  have hcap : IsCap (u.image proj) := by
    intro a ha b hb c hc hab hac hbc hsum
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
    have hxy : x ≠ y := fun e => hab (congrArg proj e)
    have hxz : x ≠ z := fun e => hac (congrArg proj e)
    have hyz : y ≠ z := fun e => hbc (congrArg proj e)
    have hx' := mem_filter.mp hx
    have hy' := mem_filter.mp hy
    have hz' := mem_filter.mp hz
    apply hs x hx'.1 y hy'.1 z hz'.1 hxy hxz hyz
    have hrem0 : k.removeNth (x + y + z) = k.removeNth (0 : Point (n + 1)) := by
      funext j
      simpa [proj, Fin.removeNth] using congrFun hsum j
    have hdot0 : dot α (x + y + z) = dot α 0 := by
      rw [dot_add_right, dot_add_right, hx'.2, hy'.2, hz'.2, dot_zero_right]
      exact zmod3_add_self_three t
    exact point_eq_of_removeNth_of_dot hk hrem0 hdot0
  have hcard : u.card = (u.image proj).card := (card_image_of_injOn hinj).symm
  rw [hcard]
  exact hu (u.image proj) hcap

private theorem card_orthog_duals {n : ℕ} {v : Point (n + 1)} (hv : v ≠ 0) :
    (univ.filter (fun α : Point (n + 1) => dot α v = 0)).card = 3 ^ n := by
  obtain ⟨k, hk⟩ := exists_coord_ne_zero hv
  let lift (β : Point n) : Point (n + 1) :=
    k.insertNth (- v k * ∑ j : Fin n, β j * v (k.succAbove j)) β
  have h_eq : univ.filter (fun α : Point (n + 1) => dot α v = 0) =
      (univ : Finset (Point n)).image lift := by
    ext α
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h0
      refine ⟨k.removeNth α, ?_⟩
      unfold dot at h0
      rw [Fin.sum_univ_succAbove _ k] at h0
      have hαk : α k = - v k * ∑ j : Fin n, α (k.succAbove j) * v (k.succAbove j) := by
        have hmul : (α k * v k + ∑ j : Fin n, α (k.succAbove j) * v (k.succAbove j)) * v k = 0 := by
          rw [h0, zero_mul]
        have hvv : v k * v k = 1 := zmod3_mul_self_eq_one (v k) hk
        calc α k = α k * (v k * v k) := by rw [hvv, mul_one]
          _ = (α k * v k + ∑ j : Fin n, α (k.succAbove j) * v (k.succAbove j)) * v k -
              v k * ∑ j : Fin n, α (k.succAbove j) * v (k.succAbove j) := by ring
          _ = 0 - v k * ∑ j : Fin n, α (k.succAbove j) * v (k.succAbove j) := by rw [hmul]
          _ = - v k * ∑ j : Fin n, α (k.succAbove j) * v (k.succAbove j) := by ring
      change lift (k.removeNth α) = α
      unfold lift
      have hsum_rem : (∑ j : Fin n, k.removeNth α j * v (k.succAbove j)) =
          ∑ j : Fin n, α (k.succAbove j) * v (k.succAbove j) := rfl
      rw [hsum_rem, ← hαk]
      simp
    · rintro ⟨β, rfl⟩
      unfold dot lift
      rw [Fin.sum_univ_succAbove _ k]
      have hsame : k.insertNth (α := fun _ => ZMod 3)
          (-v k * ∑ i : Fin n, β i * v (k.succAbove i)) β k =
          -v k * ∑ i : Fin n, β i * v (k.succAbove i) :=
        Fin.insertNth_apply_same (α := fun _ => ZMod 3) k _ β
      rw [hsame]
      have htail : (∑ j : Fin n, k.insertNth (α := fun _ => ZMod 3)
          (-v k * ∑ i : Fin n, β i * v (k.succAbove i)) β (k.succAbove j) *
          v (k.succAbove j)) = ∑ j : Fin n, β j * v (k.succAbove j) := by
        refine sum_congr rfl fun j _ => ?_
        have hs : k.insertNth (α := fun _ => ZMod 3)
            (-v k * ∑ i : Fin n, β i * v (k.succAbove i)) β (k.succAbove j) = β j :=
          Fin.insertNth_apply_succAbove (α := fun _ => ZMod 3) k _ β j
        rw [hs]
      rw [htail]
      have hvv : v k * v k = 1 := zmod3_mul_self_eq_one (v k) hk
      calc (-v k * ∑ j : Fin n, β j * v (k.succAbove j)) * v k +
            ∑ j : Fin n, β j * v (k.succAbove j)
          = (1 - v k * v k) * ∑ j : Fin n, β j * v (k.succAbove j) := by ring
        _ = 0 := by rw [hvv, sub_self, zero_mul]
  have hinj : Function.Injective lift := by
    intro β₁ β₂ h12
    have hrem := congrArg k.removeNth h12
    simpa [lift, Fin.removeNth_insertNth] using hrem
  rw [h_eq, card_image_of_injective _ hinj]
  simp [Fintype.card_pi]

private theorem card_orthog_nonZeroDuals {n : ℕ} {v : Point (n + 1)} (hv : v ≠ 0) :
    ((univ.erase (0 : Point (n + 1))).filter (fun α => dot α v = 0)).card = 3 ^ n - 1 := by
  have hfilter : (univ.erase (0 : Point (n + 1))).filter (fun α => dot α v = 0) =
      (univ.filter (fun α : Point (n + 1) => dot α v = 0)).erase 0 := by
    ext α
    simp only [mem_filter, mem_erase, mem_univ, and_true]
    tauto
  rw [hfilter, card_erase_of_mem]
  · rw [card_orthog_duals hv]
  · simp [dot_zero_left]

private lemma card_nonZeroDuals (m : ℕ) :
    (univ.erase (0 : Point m)).card = 3 ^ m - 1 := by
  rw [card_erase_of_mem (mem_univ 0)]
  simp [Fintype.card_pi]

private lemma cast_card_nonZeroDuals (n : ℕ) :
    ((univ.erase (0 : Point (n + 1))).card : ℤ) = 3 ^ (n + 1) - 1 := by
  rw [card_nonZeroDuals]
  have h1 : 1 ≤ 3 ^ (n + 1) := Nat.one_le_pow (n + 1) 3 (by decide)
  exact Int.ofNat_sub h1

private lemma cast_card_orthog_nonZeroDuals {n : ℕ} {v : Point (n + 1)} (hv : v ≠ 0) :
    (((univ.erase (0 : Point (n + 1))).filter (fun α => dot α v = 0)).card : ℤ) = 3 ^ n - 1 := by
  rw [card_orthog_nonZeroDuals hv]
  have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  exact Int.ofNat_sub h1

private lemma card_same_fiber_pairs {m : ℕ} (s : Finset (Point m)) (α : Point m) :
    (((s ×ˢ s).filter (fun p => dot α p.1 = dot α p.2)).card : ℤ) =
      fiberZ s α 0 ^ 2 + fiberZ s α 1 ^ 2 + fiberZ s α 2 ^ 2 := by
  let P := (s ×ˢ s).filter (fun p => dot α p.1 = dot α p.2)
  have hpart : P.card = ∑ t : ZMod 3, (P.filter (fun p => dot α p.1 = t)).card := by
    simpa using (sum_card_fiberwise_eq_card_filter P (univ : Finset (ZMod 3)) (fun p => dot α
      p.1)).symm
  have hbox (t : ZMod 3) :
      P.filter (fun p => dot α p.1 = t) = fiber s α t ×ˢ fiber s α t := by
    ext ⟨x, y⟩
    simp only [P, fiber, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hxt⟩
      exact ⟨⟨hx, hxt⟩, ⟨hy, hxy.symm.trans hxt⟩⟩
    · rintro ⟨⟨hx, hxt⟩, ⟨hy, hyt⟩⟩
      exact ⟨⟨⟨hx, hy⟩, hxt.trans hyt.symm⟩, hxt⟩
  have hnat : P.card =
      (fiber s α 0).card ^ 2 + (fiber s α 1).card ^ 2 + (fiber s α 2).card ^ 2 := by
    rw [hpart, sum_zmod3]
    simp only [hbox, card_product, sq]
  unfold fiberZ
  exact_mod_cast hnat

private theorem hyperplane_quadratic_sum {n : ℕ} (s : Finset (Point (n + 1))) :
    ∑ α ∈ univ.erase (0 : Point (n + 1)),
      (fiberZ s α 0 ^ 2 + fiberZ s α 1 ^ 2 + fiberZ s α 2 ^ 2) =
      (3 ^ n - 1 : ℤ) * (s.card : ℤ) ^ 2 + 2 * (3 ^ n : ℤ) * (s.card : ℤ) := by
  let D := univ.erase (0 : Point (n + 1))
  have hlhs : ∑ α ∈ D, (fiberZ s α 0 ^ 2 + fiberZ s α 1 ^ 2 + fiberZ s α 2 ^ 2) =
      ∑ p ∈ s ×ˢ s, ((D.filter (fun α => dot α (p.1 - p.2) = 0)).card : ℤ) := by
    calc ∑ α ∈ D, (fiberZ s α 0 ^ 2 + fiberZ s α 1 ^ 2 + fiberZ s α 2 ^ 2)
        = ∑ α ∈ D, (((s ×ˢ s).filter (fun p => dot α p.1 = dot α p.2)).card : ℤ) := by
            refine sum_congr rfl fun α _ => (card_same_fiber_pairs s α).symm
      _ = ∑ α ∈ D, ∑ p ∈ s ×ˢ s, (if dot α p.1 = dot α p.2 then (1 : ℤ) else 0) := by
            refine sum_congr rfl fun α _ => ?_
            simp [sum_boole]
      _ = ∑ p ∈ s ×ˢ s, ∑ α ∈ D, (if dot α (p.1 - p.2) = 0 then (1 : ℤ) else 0) := by
            rw [sum_comm]
            refine sum_congr rfl fun p _ => sum_congr rfl fun α _ => ?_
            simp [dot_sub_right, sub_eq_zero]
      _ = ∑ p ∈ s ×ˢ s, ((D.filter (fun α => dot α (p.1 - p.2) = 0)).card : ℤ) := by
            refine sum_congr rfl fun p _ => ?_
            simp [sum_boole]
  rw [hlhs]
  have hsplit : ∑ p ∈ s ×ˢ s, ((D.filter (fun α => dot α (p.1 - p.2) = 0)).card : ℤ) =
      ∑ p ∈ s ×ˢ s, ((3 ^ n - 1 : ℤ) + if p.1 = p.2 then 2 * (3 ^ n : ℤ) else 0) := by
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 = p.2
    · simp only [hp, sub_self, ↓reduceIte]
      have hall : D.filter (fun α => dot α 0 = 0) = D :=
        filter_true_of_mem fun α _ => dot_zero_right α
      rw [hall]
      have hc : (D.card : ℤ) = 3 ^ (n + 1) - 1 := cast_card_nonZeroDuals n
      rw [hc]
      ring
    · simp only [hp, ↓reduceIte, add_zero]
      exact cast_card_orthog_nonZeroDuals (sub_ne_zero.mpr hp)
  rw [hsplit, sum_add_distrib, sum_const, sum_ite, sum_const, sum_const_zero, add_zero]
  have hdiag : ((s ×ˢ s).filter (fun p => p.1 = p.2)).card = s.card := by
    have heq : (s ×ˢ s).filter (fun p => p.1 = p.2) = s.image (fun x => (x, x)) := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_product, mem_image]
      constructor
      · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨w, hw, h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨⟨hw, hw⟩, rfl⟩
    rw [heq, card_image_of_injective _ fun a b h => (Prod.mk.inj h).1]
  simp only [card_product, hdiag, nsmul_eq_mul]
  push_cast
  ring

private lemma sum_zmod3_zero_triples (a : ZMod 3 → ℤ) :
    ∑ u ∈ ((univ : Finset (ZMod 3)) ×ˢ ((univ : Finset (ZMod 3)) ×ˢ (univ : Finset (ZMod
      3)))).filter
      (fun u => u.1 + u.2.1 + u.2.2 = 0),
      a u.1 * a u.2.1 * a u.2.2 =
      a 0 ^ 3 + a 1 ^ 3 + a 2 ^ 3 + 6 * a 0 * a 1 * a 2 := by
  have huniv : ((univ : Finset (ZMod 3)) ×ˢ ((univ : Finset (ZMod 3)) ×ˢ (univ : Finset (ZMod
    3)))).filter
      (fun u => u.1 + u.2.1 + u.2.2 = 0) =
      {(0, (0, 0)), (1, (1, 1)), (2, (2, 2)),
       (0, (1, 2)), (0, (2, 1)), (1, (0, 2)),
       (1, (2, 0)), (2, (0, 1)), (2, (1, 0))} := by decide
  rw [huniv]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  ring

private lemma card_zero_dot_triples {m : ℕ} (s : Finset (Point m)) (α : Point m) :
    (((s ×ˢ (s ×ˢ s)).filter (fun t => dot α (t.1 + t.2.1 + t.2.2) = 0)).card : ℤ) =
      fiberZ s α 0 ^ 3 + fiberZ s α 1 ^ 3 + fiberZ s α 2 ^ 3 +
        6 * fiberZ s α 0 * fiberZ s α 1 * fiberZ s α 2 := by
  let T := (s ×ˢ (s ×ˢ s)).filter (fun t => dot α (t.1 + t.2.1 + t.2.2) = 0)
  let Z3 := ((univ : Finset (ZMod 3)) ×ˢ ((univ : Finset (ZMod 3)) ×ˢ (univ : Finset (ZMod
    3)))).filter
      (fun u => u.1 + u.2.1 + u.2.2 = 0)
  let lvl (t : Point m × (Point m × Point m)) : ZMod 3 × (ZMod 3 × ZMod 3) :=
    (dot α t.1, (dot α t.2.1, dot α t.2.2))
  have hmaps : ∀ t ∈ T, lvl t ∈ Z3 := by
    intro ⟨x, y, z⟩ ht
    have ht' := mem_filter.mp ht
    simp only [Z3, lvl, mem_filter, mem_product, mem_univ, true_and]
    rw [← dot_add_right, ← dot_add_right]
    exact ht'.2
  have hpart : T.card = ∑ u ∈ Z3, (T.filter (fun t => lvl t = u)).card :=
    (card_eq_sum_card_fiberwise hmaps)
  have hbox : ∀ u ∈ Z3,
      T.filter (fun t => lvl t = u) =
        fiber s α u.1 ×ˢ (fiber s α u.2.1 ×ˢ fiber s α u.2.2) := by
    intro ⟨u0, u1, u2⟩ hu
    have hu0 : u0 + u1 + u2 = 0 := (mem_filter.mp hu).2
    ext ⟨x, y, z⟩
    simp only [T, lvl, fiber, mem_filter, mem_product, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hx, hy, hz⟩, _⟩, rfl, rfl, rfl⟩
      exact ⟨⟨hx, rfl⟩, ⟨hy, rfl⟩, ⟨hz, rfl⟩⟩
    · rintro ⟨⟨hx, h0⟩, ⟨hy, h1⟩, ⟨hz, h2⟩⟩
      refine ⟨⟨⟨hx, hy, hz⟩, ?_⟩, h0, h1, h2⟩
      rw [dot_add_right, dot_add_right, h0, h1, h2, hu0]
  have hnat : (T.card : ℤ) = ∑ u ∈ Z3, fiberZ s α u.1 * fiberZ s α u.2.1 * fiberZ s α u.2.2 := by
    rw [hpart, Nat.cast_sum]
    refine sum_congr rfl fun u hu => ?_
    rw [hbox u hu, card_product, card_product]
    unfold fiberZ
    push_cast
    ring
  rw [hnat]
  exact sum_zmod3_zero_triples (fiberZ s α)

private theorem hyperplane_cubic_sum {n : ℕ} {s : Finset (Point (n + 1))} (hs : IsCap s) :
    ∑ α ∈ univ.erase (0 : Point (n + 1)),
      phi3 (fiberZ s α 0) (fiberZ s α 1) (fiberZ s α 2) =
      2 * ((3 ^ (n + 1) : ℤ) * (s.card : ℤ) - (s.card : ℤ) ^ 3) := by
  let D := univ.erase (0 : Point (n + 1))
  have hN0_sum : ∑ α ∈ D,
      (fiberZ s α 0 ^ 3 + fiberZ s α 1 ^ 3 + fiberZ s α 2 ^ 3 +
        6 * fiberZ s α 0 * fiberZ s α 1 * fiberZ s α 2) =
      (3 ^ n - 1 : ℤ) * (s.card : ℤ) ^ 3 + 2 * (3 ^ n : ℤ) * (s.card : ℤ) := by
    calc ∑ α ∈ D, (fiberZ s α 0 ^ 3 + fiberZ s α 1 ^ 3 + fiberZ s α 2 ^ 3 +
          6 * fiberZ s α 0 * fiberZ s α 1 * fiberZ s α 2)
        = ∑ α ∈ D, (((s ×ˢ (s ×ˢ s)).filter (fun t => dot α (t.1 + t.2.1 + t.2.2) = 0)).card : ℤ)
          := by
            refine sum_congr rfl fun α _ => (card_zero_dot_triples s α).symm
      _ = ∑ α ∈ D, ∑ t ∈ s ×ˢ (s ×ˢ s), (if dot α (t.1 + t.2.1 + t.2.2) = 0 then (1 : ℤ) else 0) :=
        by
            refine sum_congr rfl fun α _ => by simp [sum_boole]
      _ = ∑ t ∈ s ×ˢ (s ×ˢ s), ∑ α ∈ D, (if dot α (t.1 + t.2.1 + t.2.2) = 0 then (1 : ℤ) else 0) :=
        by
            rw [sum_comm]
      _ = ∑ t ∈ s ×ˢ (s ×ˢ s), ((D.filter (fun α => dot α (t.1 + t.2.1 + t.2.2) = 0)).card : ℤ) :=
        by
            refine sum_congr rfl fun t _ => by simp [sum_boole]
      _ = ∑ t ∈ s ×ˢ (s ×ˢ s),
            ((3 ^ n - 1 : ℤ) + if t.1 + t.2.1 + t.2.2 = 0 then 2 * (3 ^ n : ℤ) else 0) := by
            refine sum_congr rfl fun t _ => ?_
            by_cases ht : t.1 + t.2.1 + t.2.2 = 0
            · simp only [ht, ↓reduceIte]
              have hall : D.filter (fun α => dot α 0 = 0) = D :=
                filter_true_of_mem fun α _ => dot_zero_right α
              rw [hall, cast_card_nonZeroDuals]
              ring
            · simp only [ht, ↓reduceIte, add_zero]
              exact cast_card_orthog_nonZeroDuals ht
      _ = (3 ^ n - 1 : ℤ) * (s.card : ℤ) ^ 3 + 2 * (3 ^ n : ℤ) * (s.card : ℤ) := by
            rw [sum_add_distrib, sum_const, sum_ite, sum_const, sum_const_zero, add_zero]
            rw [card_zero_sum_triples_eq_card hs]
            simp only [card_product, nsmul_eq_mul]
            push_cast
            ring
  have hterm : ∀ α ∈ D,
      phi3 (fiberZ s α 0) (fiberZ s α 1) (fiberZ s α 2) =
        3 * (fiberZ s α 0 ^ 3 + fiberZ s α 1 ^ 3 + fiberZ s α 2 ^ 3 +
          6 * fiberZ s α 0 * fiberZ s α 1 * fiberZ s α 2) - (s.card : ℤ) ^ 3 := by
    intro α _
    rw [← cubic_3ap_factorization, fiberZ_sum]
  rw [sum_congr rfl hterm, sum_sub_distrib, ← mul_sum, hN0_sum, sum_const]
  simp only [nsmul_eq_mul]
  rw [cast_card_nonZeroDuals]
  ring

private theorem hyperplane_farkas_upperBound {n R M : ℕ} (hM : 1 ≤ M)
    (hu : UpperBound n R)
    (qWeight cWeight mu : ℤ)
    (hcert : ∀ a0 a1 a2 : Fin (R + 1),
      a0.val + a1.val + a2.val = M →
      mu ≤ qWeight * ((a0.val : ℤ) ^ 2 + (a1.val : ℤ) ^ 2 + (a2.val : ℤ) ^ 2) +
           cWeight * phi3 (a0.val : ℤ) (a1.val : ℤ) (a2.val : ℤ))
    (hstrict :
      qWeight * ((3 ^ n - 1 : ℤ) * (M : ℤ) ^ 2 + 2 * (3 ^ n : ℤ) * (M : ℤ)) +
      cWeight * (2 * ((3 ^ (n + 1) : ℤ) * (M : ℤ) - (M : ℤ) ^ 3)) <
      (3 ^ (n + 1) - 1 : ℤ) * mu) :
    UpperBound (n + 1) (M - 1) := by
  intro s0 hs0
  by_contra! hgt
  obtain ⟨s, hsub, hcard⟩ := exists_subset_card_eq (show M ≤ s0.card by omega)
  have hs : IsCap s := fun x hx y hy z hz => hs0 x (hsub hx) y (hsub hy) z (hsub hz)
  let D := univ.erase (0 : Point (n + 1))
  have hpoint : ∀ α ∈ D,
      mu ≤ qWeight * (fiberZ s α 0 ^ 2 + fiberZ s α 1 ^ 2 + fiberZ s α 2 ^ 2) +
           cWeight * phi3 (fiberZ s α 0) (fiberZ s α 1) (fiberZ s α 2) := by
    intro α hα
    have hα0 : α ≠ 0 := (mem_erase.mp hα).1
    let f0 : Fin (R + 1) := ⟨(fiber s α 0).card, Nat.lt_succ_of_le (fiber_upperBound hu hs hα0 0)⟩
    let f1 : Fin (R + 1) := ⟨(fiber s α 1).card, Nat.lt_succ_of_le (fiber_upperBound hu hs hα0 1)⟩
    let f2 : Fin (R + 1) := ⟨(fiber s α 2).card, Nat.lt_succ_of_le (fiber_upperBound hu hs hα0 2)⟩
    have hsum : f0.val + f1.val + f2.val = M := (fiber_card_sum s α).trans hcard
    simpa [f0, f1, f2, fiberZ] using hcert f0 f1 f2 hsum
  have hsum_ge : ∑ _α ∈ D, mu ≤
      ∑ α ∈ D, (qWeight * (fiberZ s α 0 ^ 2 + fiberZ s α 1 ^ 2 + fiberZ s α 2 ^ 2) +
                cWeight * phi3 (fiberZ s α 0) (fiberZ s α 1) (fiberZ s α 2)) :=
    sum_le_sum hpoint
  rw [sum_const, nsmul_eq_mul, cast_card_nonZeroDuals] at hsum_ge
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hyperplane_quadratic_sum s, hyperplane_cubic_sum hs,
    hcard] at hsum_ge
  omega

-- Incidence counts for pairs of independent functionals.

private lemma dot_add_left {m : ℕ} (α β x : Point m) :
    dot (α + β) x = dot α x + dot β x := by
  simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]

private def IsIndepPair {m : ℕ} (α β : Point m) : Prop :=
  α ≠ 0 ∧ β ≠ 0 ∧ β ≠ α ∧ β ≠ α + α

private instance instDecidableIsIndepPair {m : ℕ} (α β : Point m) : Decidable (IsIndepPair α β) :=
  by
  unfold IsIndepPair
  infer_instance

private def extDuals {m : ℕ} (α : Point m) : Finset (Point m) :=
  ((univ.erase 0).erase α).erase (α + α)

private def indepPairs (m : ℕ) : Finset (Point m × Point m) :=
  (univ ×ˢ univ).filter (fun p => IsIndepPair p.1 p.2)

private def cell {m : ℕ} (s : Finset (Point m)) (α β : Point m) (i j : ZMod 3) : Finset (Point m) :=
  s.filter (fun x => dot α x = i ∧ dot β x = j)

private def cellZ {m : ℕ} (s : Finset (Point m)) (α β : Point m) (i j : ZMod 3) : ℤ :=
  (cell s α β i j).card

private lemma point_two_add_self {m : ℕ} (α : Point m) : α + (α + α) = 0 := by
  calc α + (α + α) = α + α + α := by funext i; simp only [Pi.add_apply]; ring
    _ = 0 := point_add_self_three α

private lemma point_double_eq_neg {m : ℕ} (α : Point m) : α + α = -α := by
  funext i
  simp only [Pi.add_apply, Pi.neg_apply]
  exact (by decide : ∀ a : ZMod 3, a + a = -a) (α i)

private lemma point_double_ne_zero {m : ℕ} {α : Point m} (hα : α ≠ 0) : α + α ≠ 0 := by
  intro h
  apply hα
  rw [point_double_eq_neg, neg_eq_zero] at h
  exact h

private lemma point_double_ne_self {m : ℕ} {α : Point m} (hα : α ≠ 0) : α + α ≠ α := by
  intro h
  have h0 : α + (α + α) = 0 := point_two_add_self α
  rw [h] at h0
  exact point_double_ne_zero hα h0

private lemma mem_extDuals {m : ℕ} {α β : Point m} :
    β ∈ extDuals α ↔ β ≠ 0 ∧ β ≠ α ∧ β ≠ α + α := by
  simp only [extDuals, mem_erase, mem_univ, and_true]
  tauto

private lemma card_extDuals {m : ℕ} {α : Point m} (hα : α ≠ 0) :
    (extDuals α).card = 3 ^ m - 3 := by
  unfold extDuals
  have h1 : α ∈ (univ : Finset (Point m)).erase 0 := mem_erase.mpr ⟨hα, mem_univ α⟩
  have h2 : α + α ∈ ((univ : Finset (Point m)).erase 0).erase α := by
    refine mem_erase.mpr ⟨point_double_ne_self hα, mem_erase.mpr ⟨point_double_ne_zero hα, mem_univ
      _⟩⟩
  rw [card_erase_of_mem h2, card_erase_of_mem h1, card_nonZeroDuals]
  omega

private lemma cast_card_extDuals (n : ℕ) {α : Point (n + 2)} (hα : α ≠ 0) :
    ((extDuals α).card : ℤ) = 3 * (3 ^ (n + 1) - 1) := by
  rw [card_extDuals hα]
  have h3 : 3 ≤ 3 ^ (n + 2) := by
    calc 3 = 3 ^ 1 := rfl
      _ ≤ 3 ^ (n + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Int.ofNat_sub h3]
  push_cast
  ring

private lemma indepPairs_eq_biUnion (m : ℕ) :
    indepPairs m = (univ.erase (0 : Point m)).biUnion
      (fun α => (extDuals α).image (fun β => (α, β))) := by
  ext ⟨α, β⟩
  constructor
  · intro hp
    have h := (mem_filter.mp hp).2
    rcases h with ⟨hα, hβ0, hβα, hβ2⟩
    refine mem_biUnion.mpr ⟨α, mem_erase.mpr ⟨hα, mem_univ α⟩, ?_⟩
    exact mem_image.mpr ⟨β, mem_extDuals.mpr ⟨hβ0, hβα, hβ2⟩, rfl⟩
  · intro hp
    obtain ⟨α', hα', hβ'⟩ := mem_biUnion.mp hp
    obtain ⟨β', hβm, heq⟩ := mem_image.mp hβ'
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rcases mem_extDuals.mp hβm with ⟨hβ0, hβα, hβ2⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
      (mem_erase.mp hα').1, hβ0, hβα, hβ2⟩

private theorem card_indepPairs (m : ℕ) :
    (indepPairs m).card = (3 ^ m - 1) * (3 ^ m - 3) := by
  rw [indepPairs_eq_biUnion, card_biUnion]
  · have hconst : ∀ α ∈ univ.erase (0 : Point m),
        ((extDuals α).image (fun β => (α, β))).card = 3 ^ m - 3 := by
      intro α hα
      rw [card_image_of_injective _ fun b1 b2 h => (Prod.mk.inj h).2]
      exact card_extDuals (mem_erase.mp hα).1
    rw [sum_congr rfl hconst, sum_const, card_nonZeroDuals, smul_eq_mul]
  · intro α1 _ α2 _ hne
    simp only [Function.onFun, disjoint_left]
    intro p hp1 hp2
    obtain ⟨β1, _, rfl⟩ := mem_image.mp hp1
    obtain ⟨β2, _, heq⟩ := mem_image.mp hp2
    exact hne (Prod.mk.inj heq).1.symm

private lemma cast_card_indepPairs (n : ℕ) :
    ((indepPairs (n + 2)).card : ℤ) = (3 ^ (n + 2) - 1) * (3 ^ (n + 2) - 3) := by
  rw [card_indepPairs]
  have h1 : 1 ≤ 3 ^ (n + 2) := Nat.one_le_pow (n + 2) 3 (by decide)
  have h3 : 3 ≤ 3 ^ (n + 2) := by
    calc 3 = 3 ^ 1 := rfl
      _ ≤ 3 ^ (n + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  push_cast [Int.ofNat_sub h1, Int.ofNat_sub h3]
  rfl

private lemma sum_indepPairs {m : ℕ} {M : Type*} [AddCommMonoid M] (f : Point m → Point m → M) :
    ∑ p ∈ indepPairs m, f p.1 p.2 =
      ∑ α ∈ univ.erase (0 : Point m), ∑ β ∈ extDuals α, f α β := by
  rw [indepPairs_eq_biUnion, sum_biUnion]
  · refine sum_congr rfl fun α _ => ?_
    rw [sum_image fun b1 _ b2 _ h => (Prod.mk.inj h).2]
  · intro α1 _ α2 _ hne
    simp only [Function.onFun, disjoint_left]
    intro p hp1 hp2
    obtain ⟨β1, _, rfl⟩ := mem_image.mp hp1
    obtain ⟨β2, _, heq⟩ := mem_image.mp hp2
    exact hne (Prod.mk.inj heq).1.symm

private lemma isIndepPair_swap {m : ℕ} {α β : Point m} (h : IsIndepPair α β) :
    IsIndepPair β α := by
  rcases h with ⟨hα, hβ, h1, h2⟩
  refine ⟨hβ, hα, h1.symm, ?_⟩
  intro ha
  apply h2
  rw [ha, point_double_eq_neg, point_double_eq_neg, neg_neg]

private lemma isIndepPair_shear {m : ℕ} {α β : Point m} (h : IsIndepPair α β) :
    IsIndepPair (α + β) β := by
  rcases h with ⟨hα, hβ, h1, h2⟩
  refine ⟨?_, hβ, ?_, ?_⟩
  · intro hab
    apply h2
    funext i
    have hi := congrFun hab i
    simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
    exact (by decide : ∀ a b : ZMod 3, a + b = 0 → b = a + a) (α i) (β i) hi
  · intro hba
    apply hα
    funext i
    have hi := congrFun hba i
    simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
    exact (by decide : ∀ a b : ZMod 3, b = a + b → a = 0) (α i) (β i) hi
  · intro hb2
    apply h1
    funext i
    have hi := congrFun hb2 i
    simp only [Pi.add_apply] at hi ⊢
    exact (by decide : ∀ a b : ZMod 3, b = (a + b) + (a + b) → b = a) (α i) (β i) hi

private lemma isIndepPair_shear2 {m : ℕ} {α β : Point m} (h : IsIndepPair α β) :
    IsIndepPair (α + (β + β)) β := by
  have h' := isIndepPair_shear (isIndepPair_shear h)
  have heq : α + β + β = α + (β + β) := by funext i; simp only [Pi.add_apply]; ring
  rwa [heq] at h'

private lemma sum_indepPairs_swap {m : ℕ} {M : Type*} [AddCommMonoid M]
    (F : Point m → Point m → M) :
    ∑ p ∈ indepPairs m, F p.2 p.1 = ∑ p ∈ indepPairs m, F p.1 p.2 := by
  refine sum_nbij (fun p => (p.2, p.1)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ⟨α, β⟩ hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
      isIndepPair_swap (mem_filter.mp hp).2⟩
  · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
  · intro ⟨α, β⟩ hp
    exact ⟨(β, α), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
      isIndepPair_swap (mem_filter.mp hp).2⟩, rfl⟩

private lemma sum_indepPairs_shear {m : ℕ} {M : Type*} [AddCommMonoid M]
    (F : Point m → Point m → M) :
    ∑ p ∈ indepPairs m, F (p.1 + p.2) p.2 = ∑ p ∈ indepPairs m, F p.1 p.2 := by
  refine sum_nbij (fun p => (p.1 + p.2, p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ⟨α, β⟩ hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
      isIndepPair_shear (mem_filter.mp hp).2⟩
  · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
    rcases Prod.mk.inj h with ⟨hab, rfl⟩
    exact Prod.ext (add_right_cancel hab) rfl
  · intro ⟨α, β⟩ hp
    refine ⟨(α + (β + β), β), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
      isIndepPair_shear2 (mem_filter.mp hp).2⟩, ?_⟩
    refine Prod.ext ?_ rfl
    funext i
    simp only [Pi.add_apply]
    exact (by decide : ∀ a b : ZMod 3, a + (b + b) + b = a) (α i) (β i)

private lemma sum_indepPairs_shear2 {m : ℕ} {M : Type*} [AddCommMonoid M]
    (F : Point m → Point m → M) :
    ∑ p ∈ indepPairs m, F (p.1 + (p.2 + p.2)) p.2 = ∑ p ∈ indepPairs m, F p.1 p.2 := by
  calc ∑ p ∈ indepPairs m, F (p.1 + (p.2 + p.2)) p.2
      = ∑ p ∈ indepPairs m, F (p.1 + p.2 + p.2) p.2 := by
          refine sum_congr rfl fun p _ => ?_
          have h : p.1 + (p.2 + p.2) = p.1 + p.2 + p.2 := by
            funext i
            simp only [Pi.add_apply]
            ring
          rw [h]
    _ = ∑ p ∈ indepPairs m, F (p.1 + p.2) p.2 :=
          sum_indepPairs_shear (fun a b => F (a + b) b)
    _ = ∑ p ∈ indepPairs m, F p.1 p.2 :=
          sum_indepPairs_shear F

private lemma cell_swap {m : ℕ} (s : Finset (Point m)) (α β : Point m) (i j : ZMod 3) :
    cell s β α i j = cell s α β j i := by
  ext x; simp only [cell, mem_filter]; tauto

private lemma cell_shear {m : ℕ} (s : Finset (Point m)) (α β : Point m) (i j : ZMod 3) :
    cell s (α + β) β i j = cell s α β (i - j) j := by
  ext x
  simp only [cell, mem_filter, dot_add_left]
  constructor
  · rintro ⟨hx, h1, h2⟩
    refine ⟨hx, ?_, h2⟩
    rw [← h1, h2]; ring
  · rintro ⟨hx, h1, h2⟩
    refine ⟨hx, ?_, h2⟩
    rw [h1, h2]; ring

private lemma cell_shear2 {m : ℕ} (s : Finset (Point m)) (α β : Point m) (i j : ZMod 3) :
    cell s (α + (β + β)) β i j = cell s α β (i + j) j := by
  ext x
  simp only [cell, mem_filter, dot_add_left]
  constructor
  · rintro ⟨hx, h1, h2⟩
    refine ⟨hx, ?_, h2⟩
    rw [← h2]
    exact (by decide : ∀ a b i : ZMod 3, a + (b + b) = i → a = i + b) (dot α x) (dot β x) i h1
  · rintro ⟨hx, h1, h2⟩
    refine ⟨hx, ?_, h2⟩
    rw [h1, h2]
    exact (by decide : ∀ b i : ZMod 3, (i + b) + (b + b) = i) j i

private lemma cell_row_sum {m : ℕ} (s : Finset (Point m)) (α β : Point m) (i : ZMod 3) :
    (cell s α β i 0).card + (cell s α β i 1).card + (cell s α β i 2).card =
      (fiber s α i).card := by
  have h := sum_card_fiberwise_eq_card_filter (fiber s α i) (univ : Finset (ZMod 3)) (fun x => dot
    β x)
  rw [sum_zmod3] at h
  have hcell (j : ZMod 3) : (fiber s α i).filter (fun x => dot β x = j) = cell s α β i j := by
    ext x; simp only [fiber, cell, mem_filter]; tauto
  simpa [hcell] using h

private theorem cell_grid_sum {m : ℕ} (s : Finset (Point m)) (α β : Point m) :
    ((cell s α β 0 0).card + (cell s α β 0 1).card + (cell s α β 0 2).card) +
    ((cell s α β 1 0).card + (cell s α β 1 1).card + (cell s α β 1 2).card) +
    ((cell s α β 2 0).card + (cell s α β 2 1).card + (cell s α β 2 2).card) = s.card := by
  rw [cell_row_sum, cell_row_sum, cell_row_sum, fiber_card_sum]

private lemma card_orthog_extDuals {n : ℕ} {α v : Point (n + 2)}
    (hα : α ≠ 0) (hv : v ≠ 0) (hαv : dot α v = 0) :
    ((extDuals α).filter (fun β => dot β v = 0)).card = 3 ^ (n + 1) - 3 := by
  let S := univ.filter (fun β : Point (n + 2) => dot β v = 0)
  have hS : S.card = 3 ^ (n + 1) := card_orthog_duals hv
  have hfilt : (extDuals α).filter (fun β => dot β v = 0) =
      ((S.erase 0).erase α).erase (α + α) := by
    ext β
    simp only [extDuals, S, mem_filter, mem_erase, mem_univ, true_and]
    tauto
  have h0S : (0 : Point (n + 2)) ∈ S := mem_filter.mpr ⟨mem_univ 0, dot_zero_left v⟩
  have hαS : α ∈ S.erase 0 := mem_erase.mpr ⟨hα, mem_filter.mpr ⟨mem_univ α, hαv⟩⟩
  have h2S : α + α ∈ (S.erase 0).erase α := by
    refine mem_erase.mpr ⟨point_double_ne_self hα, mem_erase.mpr ⟨point_double_ne_zero hα, ?_⟩⟩
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [dot_add_left, hαv, add_zero]
  rw [hfilt, card_erase_of_mem h2S, card_erase_of_mem hαS, card_erase_of_mem h0S, hS]
  omega

private lemma cast_card_orthog_extDuals {n : ℕ} {α v : Point (n + 2)}
    (hα : α ≠ 0) (hv : v ≠ 0) (hαv : dot α v = 0) :
    (((extDuals α).filter (fun β => dot β v = 0)).card : ℤ) = 3 * (3 ^ n - 1) := by
  rw [card_orthog_extDuals hα hv hαv]
  have h3 : 3 ≤ 3 ^ (n + 1) := by
    calc 3 = 3 ^ 1 := rfl
      _ ≤ 3 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Int.ofNat_sub h3]
  push_cast
  ring

private theorem row_quadratic_sum {n : ℕ} (s : Finset (Point (n + 2)))
    {α : Point (n + 2)} (hα : α ≠ 0) (i : ZMod 3) :
    ∑ β ∈ extDuals α, (cellZ s α β i 0 ^ 2 + cellZ s α β i 1 ^ 2 + cellZ s α β i 2 ^ 2) =
      3 * ((3 ^ n - 1 : ℤ) * fiberZ s α i ^ 2 + 2 * (3 ^ n : ℤ) * fiberZ s α i) := by
  let u := fiber s α i
  have hcell_eq (β : Point (n + 2)) (j : ZMod 3) : cellZ s α β i j = fiberZ u β j := by
    unfold cellZ fiberZ cell fiber u
    congr 2
    ext x; simp only [fiber, mem_filter]; tauto
  simp_rw [hcell_eq]
  have hlhs : ∑ β ∈ extDuals α, (fiberZ u β 0 ^ 2 + fiberZ u β 1 ^ 2 + fiberZ u β 2 ^ 2) =
      ∑ p ∈ u ×ˢ u, (((extDuals α).filter (fun β => dot β (p.1 - p.2) = 0)).card : ℤ) := by
    calc ∑ β ∈ extDuals α, (fiberZ u β 0 ^ 2 + fiberZ u β 1 ^ 2 + fiberZ u β 2 ^ 2)
        = ∑ β ∈ extDuals α, (((u ×ˢ u).filter (fun p => dot β p.1 = dot β p.2)).card : ℤ) := by
            refine sum_congr rfl fun β _ => (card_same_fiber_pairs u β).symm
      _ = ∑ β ∈ extDuals α, ∑ p ∈ u ×ˢ u, (if dot β p.1 = dot β p.2 then (1 : ℤ) else 0) := by
            refine sum_congr rfl fun β _ => by simp [sum_boole]
      _ = ∑ p ∈ u ×ˢ u, ∑ β ∈ extDuals α, (if dot β (p.1 - p.2) = 0 then (1 : ℤ) else 0) := by
            rw [sum_comm]
            refine sum_congr rfl fun p _ => sum_congr rfl fun β _ => ?_
            simp [dot_sub_right, sub_eq_zero]
      _ = ∑ p ∈ u ×ˢ u, (((extDuals α).filter (fun β => dot β (p.1 - p.2) = 0)).card : ℤ) := by
            refine sum_congr rfl fun p _ => by simp [sum_boole]
  rw [hlhs]
  have hsplit : ∑ p ∈ u ×ˢ u, (((extDuals α).filter (fun β => dot β (p.1 - p.2) = 0)).card : ℤ) =
      ∑ p ∈ u ×ˢ u, (3 * (3 ^ n - 1 : ℤ) + if p.1 = p.2 then 6 * (3 ^ n : ℤ) else 0) := by
    refine sum_congr rfl fun p hp => ?_
    by_cases heq : p.1 = p.2
    · simp only [heq, sub_self, ↓reduceIte]
      have hall : (extDuals α).filter (fun β => dot β 0 = 0) = extDuals α :=
        filter_true_of_mem fun β _ => dot_zero_right β
      rw [hall, cast_card_extDuals n hα]
      ring
    · simp only [heq, ↓reduceIte, add_zero]
      rcases mem_product.mp hp with ⟨hp1, hp2⟩
      have hα0 : dot α (p.1 - p.2) = 0 := by
        rw [dot_sub_right, (mem_filter.mp hp1).2, (mem_filter.mp hp2).2, sub_self]
      exact cast_card_orthog_extDuals hα (sub_ne_zero.mpr heq) hα0
  rw [hsplit, sum_add_distrib, sum_const, sum_ite, sum_const, sum_const_zero, add_zero]
  have hdiag : ((u ×ˢ u).filter (fun p => p.1 = p.2)).card = u.card := by
    have heq : (u ×ˢ u).filter (fun p => p.1 = p.2) = u.image (fun x => (x, x)) := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_product, mem_image]
      constructor
      · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨w, hw, h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨⟨hw, hw⟩, rfl⟩
    rw [heq, card_image_of_injective _ fun a b h => (Prod.mk.inj h).1]
  simp only [card_product, hdiag, nsmul_eq_mul]
  unfold fiberZ u
  push_cast
  ring

private theorem row_cubic_sum {n : ℕ} {s : Finset (Point (n + 2))} (hs : IsCap s)
    {α : Point (n + 2)} (hα : α ≠ 0) (i : ZMod 3) :
    ∑ β ∈ extDuals α, phi3 (cellZ s α β i 0) (cellZ s α β i 1) (cellZ s α β i 2) =
      6 * ((3 ^ (n + 1) : ℤ) * fiberZ s α i - fiberZ s α i ^ 3) := by
  let u := fiber s α i
  have hu : IsCap u := fun x hx y hy z hz =>
    hs x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 z (mem_filter.mp hz).1
  have hcell_eq (β : Point (n + 2)) (j : ZMod 3) : cellZ s α β i j = fiberZ u β j := by
    unfold cellZ fiberZ cell fiber u
    congr 2
    ext x; simp only [fiber, mem_filter]; tauto
  simp_rw [hcell_eq]
  have hN0 : ∑ β ∈ extDuals α,
      (fiberZ u β 0 ^ 3 + fiberZ u β 1 ^ 3 + fiberZ u β 2 ^ 3 +
        6 * fiberZ u β 0 * fiberZ u β 1 * fiberZ u β 2) =
      3 * ((3 ^ n - 1 : ℤ) * (u.card : ℤ) ^ 3 + 2 * (3 ^ n : ℤ) * (u.card : ℤ)) := by
    calc ∑ β ∈ extDuals α, (fiberZ u β 0 ^ 3 + fiberZ u β 1 ^ 3 + fiberZ u β 2 ^ 3 +
          6 * fiberZ u β 0 * fiberZ u β 1 * fiberZ u β 2)
        = ∑ β ∈ extDuals α, (((u ×ˢ (u ×ˢ u)).filter (fun t => dot β (t.1 + t.2.1 + t.2.2) =
          0)).card : ℤ) := by
            refine sum_congr rfl fun β _ => (card_zero_dot_triples u β).symm
      _ = ∑ β ∈ extDuals α, ∑ t ∈ u ×ˢ (u ×ˢ u), (if dot β (t.1 + t.2.1 + t.2.2) = 0 then (1 : ℤ)
        else 0) := by
            refine sum_congr rfl fun β _ => by simp [sum_boole]
      _ = ∑ t ∈ u ×ˢ (u ×ˢ u), ∑ β ∈ extDuals α, (if dot β (t.1 + t.2.1 + t.2.2) = 0 then (1 : ℤ)
        else 0) := by
            rw [sum_comm]
      _ = ∑ t ∈ u ×ˢ (u ×ˢ u), (((extDuals α).filter (fun β => dot β (t.1 + t.2.1 + t.2.2) =
        0)).card : ℤ) := by
            refine sum_congr rfl fun t _ => by simp [sum_boole]
      _ = ∑ t ∈ u ×ˢ (u ×ˢ u),
            (3 * (3 ^ n - 1 : ℤ) + if t.1 + t.2.1 + t.2.2 = 0 then 6 * (3 ^ n : ℤ) else 0) := by
            refine sum_congr rfl fun t ht => ?_
            by_cases h0 : t.1 + t.2.1 + t.2.2 = 0
            · simp only [h0, ↓reduceIte]
              have hall : (extDuals α).filter (fun β => dot β 0 = 0) = extDuals α :=
                filter_true_of_mem fun β _ => dot_zero_right β
              rw [hall, cast_card_extDuals n hα]
              ring
            · simp only [h0, ↓reduceIte, add_zero]
              rcases mem_product.mp ht with ⟨ht1, ht23⟩
              rcases mem_product.mp ht23 with ⟨ht2, ht3⟩
              have hα0 : dot α (t.1 + t.2.1 + t.2.2) = 0 := by
                rw [dot_add_right, dot_add_right,
                  (mem_filter.mp ht1).2, (mem_filter.mp ht2).2, (mem_filter.mp ht3).2]
                exact zmod3_add_self_three i
              exact cast_card_orthog_extDuals hα h0 hα0
      _ = 3 * ((3 ^ n - 1 : ℤ) * (u.card : ℤ) ^ 3 + 2 * (3 ^ n : ℤ) * (u.card : ℤ)) := by
            rw [sum_add_distrib, sum_const, sum_ite, sum_const, sum_const_zero, add_zero]
            rw [card_zero_sum_triples_eq_card hu]
            simp only [card_product, nsmul_eq_mul]
            push_cast
            ring
  have hterm : ∀ β ∈ extDuals α,
      phi3 (fiberZ u β 0) (fiberZ u β 1) (fiberZ u β 2) =
        3 * (fiberZ u β 0 ^ 3 + fiberZ u β 1 ^ 3 + fiberZ u β 2 ^ 3 +
          6 * fiberZ u β 0 * fiberZ u β 1 * fiberZ u β 2) - (u.card : ℤ) ^ 3 := by
    intro β _
    rw [← cubic_3ap_factorization, fiberZ_sum]
  rw [sum_congr rfl hterm, sum_sub_distrib, ← mul_sum, hN0, sum_const]
  simp only [nsmul_eq_mul]
  rw [cast_card_extDuals n hα]
  unfold fiberZ u
  ring

private lemma card_cross_zero_dot_triples {m : ℕ} (s : Finset (Point m)) (α β : Point m) :
    (((fiber s α 0 ×ˢ (fiber s α 1 ×ˢ fiber s α 2)).filter
      (fun t => dot β (t.1 + t.2.1 + t.2.2) = 0)).card : ℤ) =
      crossCubic3x3
        (cellZ s α β 0 0) (cellZ s α β 0 1) (cellZ s α β 0 2)
        (cellZ s α β 1 0) (cellZ s α β 1 1) (cellZ s α β 1 2)
        (cellZ s α β 2 0) (cellZ s α β 2 1) (cellZ s α β 2 2) := by
  let B := (fiber s α 0 ×ˢ (fiber s α 1 ×ˢ fiber s α 2)).filter
    (fun t => dot β (t.1 + t.2.1 + t.2.2) = 0)
  let Z3 := ((univ : Finset (ZMod 3)) ×ˢ ((univ : Finset (ZMod 3)) ×ˢ (univ : Finset (ZMod
    3)))).filter
    (fun u => u.1 + u.2.1 + u.2.2 = 0)
  let lvl (t : Point m × (Point m × Point m)) : ZMod 3 × (ZMod 3 × ZMod 3) :=
    (dot β t.1, (dot β t.2.1, dot β t.2.2))
  have hmaps : ∀ t ∈ B, lvl t ∈ Z3 := by
    intro ⟨x, y, z⟩ ht
    have ht' := mem_filter.mp ht
    simp only [Z3, lvl, mem_filter, mem_product, mem_univ, true_and]
    rw [← dot_add_right, ← dot_add_right]
    exact ht'.2
  have hpart : B.card = ∑ u ∈ Z3, (B.filter (fun t => lvl t = u)).card :=
    card_eq_sum_card_fiberwise hmaps
  have hbox : ∀ u ∈ Z3,
      B.filter (fun t => lvl t = u) =
        cell s α β 0 u.1 ×ˢ (cell s α β 1 u.2.1 ×ˢ cell s α β 2 u.2.2) := by
    intro ⟨u0, u1, u2⟩ hu
    have hu0 : u0 + u1 + u2 = 0 := (mem_filter.mp hu).2
    ext ⟨x, y, z⟩
    simp only [B, lvl, fiber, cell, mem_filter, mem_product, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨hx, hx0⟩, ⟨hy, hy1⟩, ⟨hz, hz2⟩⟩, _⟩, rfl, rfl, rfl⟩
      exact ⟨⟨hx, hx0, rfl⟩, ⟨hy, hy1, rfl⟩, ⟨hz, hz2, rfl⟩⟩
    · rintro ⟨⟨hx, hx0, hbx⟩, ⟨hy, hy1, hby⟩, ⟨hz, hz2, hbz⟩⟩
      refine ⟨⟨⟨⟨hx, hx0⟩, ⟨hy, hy1⟩, ⟨hz, hz2⟩⟩, ?_⟩, hbx, hby, hbz⟩
      rw [dot_add_right, dot_add_right, hbx, hby, hbz, hu0]
  have hnat : (B.card : ℤ) =
      ∑ u ∈ Z3, cellZ s α β 0 u.1 * cellZ s α β 1 u.2.1 * cellZ s α β 2 u.2.2 := by
    rw [hpart, Nat.cast_sum]
    refine sum_congr rfl fun u hu => ?_
    rw [hbox u hu, card_product, card_product]
    unfold cellZ
    push_cast
    ring
  rw [hnat]
  have huniv : Z3 =
      {(0, (0, 0)), (0, (1, 2)), (0, (2, 1)),
       (1, (0, 2)), (1, (1, 1)), (1, (2, 0)),
       (2, (0, 1)), (2, (1, 0)), (2, (2, 2))} := by decide
  rw [huniv]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  unfold crossCubic3x3
  ring

private theorem cross_cubic_sum {n : ℕ} {s : Finset (Point (n + 2))} (hs : IsCap s)
    {α : Point (n + 2)} (hα : α ≠ 0) :
    ∑ β ∈ extDuals α,
      crossCubic3x3
        (cellZ s α β 0 0) (cellZ s α β 0 1) (cellZ s α β 0 2)
        (cellZ s α β 1 0) (cellZ s α β 1 1) (cellZ s α β 1 2)
        (cellZ s α β 2 0) (cellZ s α β 2 1) (cellZ s α β 2 2) =
      3 * (3 ^ n - 1 : ℤ) * fiberZ s α 0 * fiberZ s α 1 * fiberZ s α 2 := by
  let P := fiber s α 0 ×ˢ (fiber s α 1 ×ˢ fiber s α 2)
  calc ∑ β ∈ extDuals α,
        crossCubic3x3
          (cellZ s α β 0 0) (cellZ s α β 0 1) (cellZ s α β 0 2)
          (cellZ s α β 1 0) (cellZ s α β 1 1) (cellZ s α β 1 2)
          (cellZ s α β 2 0) (cellZ s α β 2 1) (cellZ s α β 2 2)
      = ∑ β ∈ extDuals α, (((P.filter (fun t => dot β (t.1 + t.2.1 + t.2.2) = 0)).card : ℤ)) := by
          refine sum_congr rfl fun β _ => (card_cross_zero_dot_triples s α β).symm
    _ = ∑ β ∈ extDuals α, ∑ t ∈ P, (if dot β (t.1 + t.2.1 + t.2.2) = 0 then (1 : ℤ) else 0) := by
          refine sum_congr rfl fun β _ => by simp [sum_boole]
    _ = ∑ t ∈ P, ∑ β ∈ extDuals α, (if dot β (t.1 + t.2.1 + t.2.2) = 0 then (1 : ℤ) else 0) := by
          rw [sum_comm]
    _ = ∑ t ∈ P, (((extDuals α).filter (fun β => dot β (t.1 + t.2.1 + t.2.2) = 0)).card : ℤ) := by
          refine sum_congr rfl fun t _ => by simp [sum_boole]
    _ = ∑ _t ∈ P, (3 * (3 ^ n - 1 : ℤ)) := by
          refine sum_congr rfl fun ⟨x, y, z⟩ ht => ?_
          rcases mem_product.mp ht with ⟨hx, hyz⟩
          rcases mem_product.mp hyz with ⟨hy, hz⟩
          have hx0 := (mem_filter.mp hx).2
          have hy1 := (mem_filter.mp hy).2
          have hz2 := (mem_filter.mp hz).2
          have hxy : x ≠ y := fun e => by
            have := hx0.symm.trans (congrArg (dot α) e |>.trans hy1); revert this; decide
          have hxz : x ≠ z := fun e => by
            have := hx0.symm.trans (congrArg (dot α) e |>.trans hz2); revert this; decide
          have hyz' : y ≠ z := fun e => by
            have := hy1.symm.trans (congrArg (dot α) e |>.trans hz2); revert this; decide
          have hsum_ne : x + y + z ≠ 0 :=
            hs x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 z (mem_filter.mp hz).1 hxy hxz hyz'
          have hα0 : dot α (x + y + z) = 0 := by
            rw [dot_add_right, dot_add_right, hx0, hy1, hz2]; decide
          exact cast_card_orthog_extDuals hα hsum_ne hα0
    _ = 3 * (3 ^ n - 1 : ℤ) * fiberZ s α 0 * fiberZ s α 1 * fiberZ s α 2 := by
          rw [sum_const, nsmul_eq_mul]
          simp only [P, card_product]
          unfold fiberZ
          push_cast
          ring

private theorem row_inherits_subcap_predicate {n : ℕ}
    (validLine : ℕ → ℕ → ℕ → Bool)
    (hsym : ∀ a b c : ℕ,
      validLine a b c = validLine a c b ∧
      validLine a b c = validLine b a c ∧
      validLine a b c = validLine b c a ∧
      validLine a b c = validLine c a b ∧
      validLine a b c = validLine c b a)
    (hsub : ∀ (s' : Finset (Point (n + 1))), IsCap s' →
      ∀ γ' : Point (n + 1), γ' ≠ 0 →
        validLine (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card = true)
    {s : Finset (Point (n + 2))} (hs : IsCap s)
    {α β : Point (n + 2)} (hind : IsIndepPair α β) (i : ZMod 3) :
    validLine (cell s α β i 0).card (cell s α β i 1).card (cell s α β i 2).card = true := by
  obtain ⟨k, hk⟩ := exists_coord_ne_zero hind.1
  let u := fiber s α i
  let proj : Point (n + 2) → Point (n + 1) := k.removeNth
  let s' : Finset (Point (n + 1)) := u.image proj
  have hinj : Set.InjOn proj u := by
    intro x hx y hy hxy
    exact point_eq_of_removeNth_of_dot hk hxy
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hs' : IsCap s' := by
    intro a ha b hb c hc hab hac hbc hsum
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
    apply hs x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 z (mem_filter.mp hz).1
      (fun e => hab (congrArg proj e)) (fun e => hac (congrArg proj e)) (fun e => hbc (congrArg
        proj e))
    have hrem0 : k.removeNth (x + y + z) = k.removeNth (0 : Point (n + 2)) := by
      funext j; simpa [proj, Fin.removeNth] using congrFun hsum j
    have hdot0 : dot α (x + y + z) = dot α 0 := by
      rw [dot_add_right, dot_add_right, (mem_filter.mp hx).2, (mem_filter.mp hy).2,
        (mem_filter.mp hz).2, dot_zero_right]
      exact zmod3_add_self_three i
    exact point_eq_of_removeNth_of_dot hk hrem0 hdot0
  let γ' : Point (n + 1) := fun j => β (k.succAbove j) - β k * α k * α (k.succAbove j)
  have hγ' : γ' ≠ 0 := by
    intro h0
    rcases hind with ⟨_, hβ0, hβα, hβ2⟩
    let c := β k * α k
    have hβ_eq : β = fun idx => c * α idx := by
      have hrem_eq : k.removeNth β = k.removeNth (fun idx => c * α idx) := by
        funext j
        have hj : γ' j = 0 := congrFun h0 j
        dsimp [γ', c, Fin.removeNth] at hj ⊢
        exact sub_eq_zero.mp hj
      have hk_eq : β k = (fun idx => c * α idx) k := by
        dsimp [c]
        calc β k = β k * (α k * α k) := by rw [zmod3_mul_self_eq_one (α k) hk, mul_one]
          _ = β k * α k * α k := by ring
      have hins : k.insertNth (β k) (k.removeNth β) =
          k.insertNth ((fun idx => c * α idx) k) (k.removeNth (fun idx => c * α idx)) := by
        rw [hk_eq, hrem_eq]
      simpa using hins
    have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 :=
      (by decide : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2) c
    rcases hc_cases with hc0 | hc1 | hc2
    · apply hβ0; rw [hβ_eq]; funext idx; simp [hc0]
    · apply hβα; rw [hβ_eq]; funext idx; simp [hc1]
    · apply hβ2; rw [hβ_eq]; funext idx
      simp only [hc2, Pi.add_apply]
      exact (by decide : ∀ a : ZMod 3, (2 : ZMod 3) * a = a + a) (α idx)
  have hdot_rel : ∀ x ∈ u, dot β x = β k * α k * i + dot γ' (proj x) := by
    intro x hx
    have hxi : dot α x = i := (mem_filter.mp hx).2
    unfold dot at hxi ⊢
    rw [Fin.sum_univ_succAbove _ k] at hxi ⊢
    have hxk : x k = α k * (i - ∑ j : Fin (n + 1), α (k.succAbove j) * x (k.succAbove j)) := by
      have h1 : α k * x k = i - ∑ j : Fin (n + 1), α (k.succAbove j) * x (k.succAbove j) :=
        eq_sub_of_add_eq hxi
      calc x k = (α k * α k) * x k := by rw [zmod3_mul_self_eq_one (α k) hk, one_mul]
        _ = α k * (α k * x k) := by ring
        _ = α k * (i - ∑ j : Fin (n + 1), α (k.succAbove j) * x (k.succAbove j)) := by rw [h1]
    rw [hxk]
    dsimp [γ', proj, Fin.removeNth]
    have hsum_sub : ∑ j : Fin (n + 1),
        (β (k.succAbove j) - β k * α k * α (k.succAbove j)) * x (k.succAbove j) =
        (∑ j : Fin (n + 1), β (k.succAbove j) * x (k.succAbove j)) -
        β k * α k * ∑ j : Fin (n + 1), α (k.succAbove j) * x (k.succAbove j) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => by ring
    rw [hsum_sub]
    ring
  let sh : ZMod 3 := β k * α k * i
  have hcard_rel (j : ZMod 3) : (cell s α β i j).card = (fiber s' γ' (j - sh)).card := by
    have himg : fiber s' γ' (j - sh) = (cell s α β i j).image proj := by
      ext y
      simp only [fiber, s', cell, mem_filter, mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        refine ⟨x, ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2, ?_⟩, rfl⟩
        rw [hdot_rel x hx, hy]; ring
      · rintro ⟨x, ⟨hxs, hxa, hxb⟩, rfl⟩
        have hxu : x ∈ u := mem_filter.mpr ⟨hxs, hxa⟩
        refine ⟨⟨x, hxu, rfl⟩, ?_⟩
        have hd := hdot_rel x hxu
        rw [hxb] at hd
        dsimp [sh]
        rw [hd]; ring
    have hinj_cell : Set.InjOn proj (cell s α β i j) := by
      intro x hx y hy hxy
      exact hinj (mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩)
                 (mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.1⟩) hxy
    rw [himg, card_image_of_injOn hinj_cell]
  rw [hcard_rel 0, hcard_rel 1, hcard_rel 2]
  have hbase := hsub s' hs' γ' hγ'
  have hsh : sh = 0 ∨ sh = 1 ∨ sh = 2 :=
    (by decide : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2) sh
  rcases hsh with h0 | h1 | h2
  · simp only [h0, sub_zero]; exact hbase
  · have e0 : (0 : ZMod 3) - 1 = 2 := by decide
    have e1 : (1 : ZMod 3) - 1 = 0 := by decide
    have e2 : (2 : ZMod 3) - 1 = 1 := by decide
    rw [h1, e0, e1, e2, ← (hsym _ _ _).2.2.2.1]; exact hbase
  · have e0 : (0 : ZMod 3) - 2 = 1 := by decide
    have e1 : (1 : ZMod 3) - 2 = 2 := by decide
    have e2 : (2 : ZMod 3) - 2 = 0 := by decide
    rw [h2, e0, e1, e2, ← (hsym _ _ _).2.2.1]; exact hbase

private def sort3 (a b c : ℕ) : ℕ × ℕ × ℕ :=
  if a ≤ b then
    if b ≤ c then (a, b, c) else if a ≤ c then (a, c, b) else (c, a, b)
  else
    if a ≤ c then (b, a, c) else if b ≤ c then (b, c, a) else (c, b, a)

private def pencilDualVal (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (r00 r01 r02 r10 r11 r12 r20 r21 r22 : ℕ) : ℤ :=
  let a0 := r00 + r01 + r02
  let a1 := r10 + r11 + r12
  let a2 := r20 + r21 + r22
  let T := sort3 a0 a1 a2
  wCnt T +
  wPC T * crossCubic3x3 r00 r01 r02 r10 r11 r12 r20 r21 r22 +
  wQ T a0 * ((r00 : ℤ) ^ 2 + (r01 : ℤ) ^ 2 + (r02 : ℤ) ^ 2) + wC T a0 * phi3 r00 r01 r02 +
  wQ T a1 * ((r10 : ℤ) ^ 2 + (r11 : ℤ) ^ 2 + (r12 : ℤ) ^ 2) + wC T a1 * phi3 r10 r11 r12 +
  wQ T a2 * ((r20 : ℤ) ^ 2 + (r21 : ℤ) ^ 2 + (r22 : ℤ) ^ 2) + wC T a2 * phi3 r20 r21 r22

private def gridDualVal (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℕ) : ℤ :=
  pencilDualVal wCnt wPC wQ wC c00 c01 c02 c10 c11 c12 c20 c21 c22 +
  pencilDualVal wCnt wPC wQ wC c00 c10 c20 c01 c11 c21 c02 c12 c22 +
  pencilDualVal wCnt wPC wQ wC c00 c21 c12 c10 c01 c22 c20 c11 c02 +
  pencilDualVal wCnt wPC wQ wC c00 c11 c22 c10 c21 c02 c20 c01 c12

private def coupledHyperplaneVal (n : ℕ) (yQ yC : ℤ)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (a0 a1 a2 : ℕ) : ℤ :=
  let T := sort3 a0 a1 a2
  yQ * ((a0 : ℤ) ^ 2 + (a1 : ℤ) ^ 2 + (a2 : ℤ) ^ 2) +
  yC * phi3 a0 a1 a2 -
  12 * (
    (3 ^ (n + 1) - 1 : ℤ) * wCnt T +
    (3 ^ n - 1 : ℤ) * (a0 : ℤ) * (a1 : ℤ) * (a2 : ℤ) * wPC T +
    wQ T a0 * ((3 ^ n - 1 : ℤ) * (a0 : ℤ) ^ 2 + 2 * (3 ^ n : ℤ) * (a0 : ℤ)) +
    wC T a0 * (2 * ((3 ^ (n + 1) : ℤ) * (a0 : ℤ) - (a0 : ℤ) ^ 3)) +
    wQ T a1 * ((3 ^ n - 1 : ℤ) * (a1 : ℤ) ^ 2 + 2 * (3 ^ n : ℤ) * (a1 : ℤ)) +
    wC T a1 * (2 * ((3 ^ (n + 1) : ℤ) * (a1 : ℤ) - (a1 : ℤ) ^ 3)) +
    wQ T a2 * ((3 ^ n - 1 : ℤ) * (a2 : ℤ) ^ 2 + 2 * (3 ^ n : ℤ) * (a2 : ℤ)) +
    wC T a2 * (2 * ((3 ^ (n + 1) : ℤ) * (a2 : ℤ) - (a2 : ℤ) ^ 3))
  )

private def all12LinesValid (validLine : ℕ → ℕ → ℕ → Bool)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℕ) : Bool :=
  validLine c00 c01 c02 && validLine c10 c11 c12 && validLine c20 c21 c22 &&
  validLine c00 c10 c20 && validLine c01 c11 c21 && validLine c02 c12 c22 &&
  validLine c00 c21 c12 && validLine c10 c01 c22 && validLine c20 c11 c02 &&
  validLine c00 c11 c22 && validLine c10 c21 c02 && validLine c20 c01 c12

private lemma sum_extDuals_pencilDualVal {n : ℕ} {s : Finset (Point (n + 2))} (hs : IsCap s)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    {α : Point (n + 2)} (hα : α ≠ 0) :
    ∑ β ∈ extDuals α,
      pencilDualVal wCnt wPC wQ wC
        (cell s α β 0 0).card (cell s α β 0 1).card (cell s α β 0 2).card
        (cell s α β 1 0).card (cell s α β 1 1).card (cell s α β 1 2).card
        (cell s α β 2 0).card (cell s α β 2 1).card (cell s α β 2 2).card =
    3 * (
      let a0 := (fiber s α 0).card
      let a1 := (fiber s α 1).card
      let a2 := (fiber s α 2).card
      let T := sort3 a0 a1 a2
      (3 ^ (n + 1) - 1 : ℤ) * wCnt T +
      (3 ^ n - 1 : ℤ) * (a0 : ℤ) * (a1 : ℤ) * (a2 : ℤ) * wPC T +
      wQ T a0 * ((3 ^ n - 1 : ℤ) * (a0 : ℤ) ^ 2 + 2 * (3 ^ n : ℤ) * (a0 : ℤ)) +
      wC T a0 * (2 * ((3 ^ (n + 1) : ℤ) * (a0 : ℤ) - (a0 : ℤ) ^ 3)) +
      wQ T a1 * ((3 ^ n - 1 : ℤ) * (a1 : ℤ) ^ 2 + 2 * (3 ^ n : ℤ) * (a1 : ℤ)) +
      wC T a1 * (2 * ((3 ^ (n + 1) : ℤ) * (a1 : ℤ) - (a1 : ℤ) ^ 3)) +
      wQ T a2 * ((3 ^ n - 1 : ℤ) * (a2 : ℤ) ^ 2 + 2 * (3 ^ n : ℤ) * (a2 : ℤ)) +
      wC T a2 * (2 * ((3 ^ (n + 1) : ℤ) * (a2 : ℤ) - (a2 : ℤ) ^ 3))
    ) := by
  let a0 := (fiber s α 0).card
  let a1 := (fiber s α 1).card
  let a2 := (fiber s α 2).card
  let T := sort3 a0 a1 a2
  have hrewrite : ∀ β ∈ extDuals α,
      pencilDualVal wCnt wPC wQ wC
        (cell s α β 0 0).card (cell s α β 0 1).card (cell s α β 0 2).card
        (cell s α β 1 0).card (cell s α β 1 1).card (cell s α β 1 2).card
        (cell s α β 2 0).card (cell s α β 2 1).card (cell s α β 2 2).card =
      wCnt T +
      wPC T * crossCubic3x3
        (cellZ s α β 0 0) (cellZ s α β 0 1) (cellZ s α β 0 2)
        (cellZ s α β 1 0) (cellZ s α β 1 1) (cellZ s α β 1 2)
        (cellZ s α β 2 0) (cellZ s α β 2 1) (cellZ s α β 2 2) +
      wQ T a0 * (cellZ s α β 0 0 ^ 2 + cellZ s α β 0 1 ^ 2 + cellZ s α β 0 2 ^ 2) +
      wC T a0 * phi3 (cellZ s α β 0 0) (cellZ s α β 0 1) (cellZ s α β 0 2) +
      wQ T a1 * (cellZ s α β 1 0 ^ 2 + cellZ s α β 1 1 ^ 2 + cellZ s α β 1 2 ^ 2) +
      wC T a1 * phi3 (cellZ s α β 1 0) (cellZ s α β 1 1) (cellZ s α β 1 2) +
      wQ T a2 * (cellZ s α β 2 0 ^ 2 + cellZ s α β 2 1 ^ 2 + cellZ s α β 2 2 ^ 2) +
      wC T a2 * phi3 (cellZ s α β 2 0) (cellZ s α β 2 1) (cellZ s α β 2 2) := by
    intro β _
    unfold pencilDualVal
    rw [cell_row_sum s α β 0, cell_row_sum s α β 1, cell_row_sum s α β 2]
    rfl
  rw [sum_congr rfl hrewrite]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_add_distrib, sum_add_distrib, sum_add_distrib]
  simp only [sum_const, nsmul_eq_mul, ← mul_sum]
  rw [cast_card_extDuals n hα, cross_cubic_sum hs hα,
    row_quadratic_sum s hα 0, row_cubic_sum hs hα 0,
    row_quadratic_sum s hα 1, row_cubic_sum hs hα 1,
    row_quadratic_sum s hα 2, row_cubic_sum hs hα 2]
  unfold fiberZ a0 a1 a2 T
  ring

private theorem codim2_flag_farkas_upperBound {n R₁ R₂ M : ℕ} (hM : 1 ≤ M)
    (hu₂ : UpperBound n R₂)
    (hu₁ : UpperBound (n + 1) R₁)
    (validLine : ℕ → ℕ → ℕ → Bool)
    (hsym : ∀ a b c : ℕ,
      validLine a b c = validLine a c b ∧
      validLine a b c = validLine b a c ∧
      validLine a b c = validLine b c a ∧
      validLine a b c = validLine c a b ∧
      validLine a b c = validLine c b a)
    (hsub : ∀ (s' : Finset (Point (n + 1))), IsCap s' →
      ∀ γ' : Point (n + 1), γ' ≠ 0 →
        validLine (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card = true)
    (yQ yC muX muZ : ℤ)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ)
    (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (hX : ∀ a0 a1 a2 : Fin (R₁ + 1),
      a0.val + a1.val + a2.val = M →
      muX ≤ coupledHyperplaneVal n yQ yC wCnt wPC wQ wC a0.val a1.val a2.val)
    (hZ : ∀ c00 c01 c02 c10 c11 c12 c20 c21 c22 : Fin (R₂ + 1),
      (c00.val + c01.val + c02.val) + (c10.val + c11.val + c12.val) + (c20.val + c21.val + c22.val)
        = M →
      all12LinesValid validLine
        c00.val c01.val c02.val c10.val c11.val c12.val c20.val c21.val c22.val = true →
      muZ ≤ gridDualVal wCnt wPC wQ wC
        c00.val c01.val c02.val c10.val c11.val c12.val c20.val c21.val c22.val)
    (hstrict :
      yQ * ((3 ^ (n + 1) - 1 : ℤ) * (M : ℤ) ^ 2 + 2 * (3 ^ (n + 1) : ℤ) * (M : ℤ)) +
      yC * (2 * ((3 ^ (n + 2) : ℤ) * (M : ℤ) - (M : ℤ) ^ 3)) <
      (3 ^ (n + 2) - 1 : ℤ) * muX +
      (3 ^ (n + 2) - 1 : ℤ) * (3 ^ (n + 2) - 3 : ℤ) * muZ) :
    UpperBound (n + 2) (M - 1) := by
  intro s0 hs0
  by_contra! hgt
  obtain ⟨s, hsub_s, hcard⟩ := exists_subset_card_eq (show M ≤ s0.card by omega)
  have hs : IsCap s := fun x hx y hy z hz => hs0 x (hsub_s hx) y (hsub_s hy) z (hsub_s hz)
  let D₁ := univ.erase (0 : Point (n + 2))
  let D₂ := indepPairs (n + 2)
  have hcell_le {α β : Point (n + 2)} (hind : IsIndepPair α β) (i j : ZMod 3) :
      (cell s α β i j).card ≤ R₂ := by
    let bnd (a b c : ℕ) : Bool := decide (a ≤ R₂ ∧ b ≤ R₂ ∧ c ≤ R₂)
    have hsym_b : ∀ a b c : ℕ,
        bnd a b c = bnd a c b ∧ bnd a b c = bnd b a c ∧ bnd a b c = bnd b c a ∧
        bnd a b c = bnd c a b ∧ bnd a b c = bnd c b a := by
      intro a b c; simp only [bnd, decide_eq_decide]; tauto
    have hsub_b : ∀ (s' : Finset (Point (n + 1))), IsCap s' →
        ∀ γ' : Point (n + 1), γ' ≠ 0 →
          bnd (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card = true := by
      intro s' hs' γ' hγ'
      simp only [bnd, decide_eq_true_eq]
      exact ⟨fiber_upperBound hu₂ hs' hγ' 0, fiber_upperBound hu₂ hs' hγ' 1, fiber_upperBound hu₂
        hs' hγ' 2⟩
    have hrow := row_inherits_subcap_predicate bnd hsym_b hsub_b hs hind i
    simp only [bnd, decide_eq_true_eq] at hrow
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := (by decide : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2) j
    rcases hj with rfl | rfl | rfl
    · exact hrow.1
    · exact hrow.2.1
    · exact hrow.2.2
  have hsumX : (D₁.card : ℤ) * muX ≤
      ∑ α ∈ D₁, coupledHyperplaneVal n yQ yC wCnt wPC wQ wC
        (fiber s α 0).card (fiber s α 1).card (fiber s α 2).card := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun α hα => ?_
    have hα0 := (mem_erase.mp hα).1
    let f0 : Fin (R₁ + 1) := ⟨(fiber s α 0).card, Nat.lt_succ_of_le (fiber_upperBound hu₁ hs hα0 0)⟩
    let f1 : Fin (R₁ + 1) := ⟨(fiber s α 1).card, Nat.lt_succ_of_le (fiber_upperBound hu₁ hs hα0 1)⟩
    let f2 : Fin (R₁ + 1) := ⟨(fiber s α 2).card, Nat.lt_succ_of_le (fiber_upperBound hu₁ hs hα0 2)⟩
    exact hX f0 f1 f2 ((fiber_card_sum s α).trans hcard)
  have hsumZ : (D₂.card : ℤ) * muZ ≤
      ∑ p ∈ D₂, gridDualVal wCnt wPC wQ wC
        (cell s p.1 p.2 0 0).card (cell s p.1 p.2 0 1).card (cell s p.1 p.2 0 2).card
        (cell s p.1 p.2 1 0).card (cell s p.1 p.2 1 1).card (cell s p.1 p.2 1 2).card
        (cell s p.1 p.2 2 0).card (cell s p.1 p.2 2 1).card (cell s p.1 p.2 2 2).card := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun ⟨α, β⟩ hp => ?_
    have hind : IsIndepPair α β := (mem_filter.mp hp).2
    let mkC (i j : ZMod 3) : Fin (R₂ + 1) := ⟨(cell s α β i j).card, Nat.lt_succ_of_le (hcell_le
      hind i j)⟩
    have h12 : all12LinesValid validLine
        (cell s α β 0 0).card (cell s α β 0 1).card (cell s α β 0 2).card
        (cell s α β 1 0).card (cell s α β 1 1).card (cell s α β 1 2).card
        (cell s α β 2 0).card (cell s α β 2 1).card (cell s α β 2 2).card = true := by
      unfold all12LinesValid
      have r0 := row_inherits_subcap_predicate validLine hsym hsub hs hind 0
      have r1 := row_inherits_subcap_predicate validLine hsym hsub hs hind 1
      have r2 := row_inherits_subcap_predicate validLine hsym hsub hs hind 2
      have c0 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_swap hind) 0
      have c1 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_swap hind) 1
      have c2 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_swap hind) 2
      simp only [cell_swap] at c0 c1 c2
      have d0 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_shear hind) 0
      have d1 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_shear hind) 1
      have d2 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_shear hind) 2
      simp only [cell_shear,
        show (0 : ZMod 3) - 0 = 0 by decide, show (0 : ZMod 3) - 1 = 2 by decide, show (0 : ZMod 3)
          - 2 = 1 by decide,
        show (1 : ZMod 3) - 0 = 1 by decide, show (1 : ZMod 3) - 1 = 0 by decide, show (1 : ZMod 3)
          - 2 = 2 by decide,
        show (2 : ZMod 3) - 0 = 2 by decide, show (2 : ZMod 3) - 1 = 1 by decide, show (2 : ZMod 3)
          - 2 = 0 by decide] at d0 d1 d2
      have g0 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_shear2 hind) 0
      have g1 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_shear2 hind) 1
      have g2 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_shear2 hind) 2
      simp only [cell_shear2,
        show (0 : ZMod 3) + 0 = 0 by decide, show (0 : ZMod 3) + 1 = 1 by decide, show (0 : ZMod 3)
          + 2 = 2 by decide,
        show (1 : ZMod 3) + 0 = 1 by decide, show (1 : ZMod 3) + 1 = 2 by decide, show (1 : ZMod 3)
          + 2 = 0 by decide,
        show (2 : ZMod 3) + 0 = 2 by decide, show (2 : ZMod 3) + 1 = 0 by decide, show (2 : ZMod 3)
          + 2 = 1 by decide] at g0 g1 g2
      simp [r0, r1, r2, c0, c1, c2, d0, d1, d2, g0, g1, g2]
    exact hZ (mkC 0 0) (mkC 0 1) (mkC 0 2) (mkC 1 0) (mkC 1 1) (mkC 1 2) (mkC 2 0) (mkC 2 1) (mkC 2
      2)
      ((cell_grid_sum s α β).trans hcard) h12
  let P0 (α β : Point (n + 2)) : ℤ :=
    pencilDualVal wCnt wPC wQ wC
      (cell s α β 0 0).card (cell s α β 0 1).card (cell s α β 0 2).card
      (cell s α β 1 0).card (cell s α β 1 1).card (cell s α β 1 2).card
      (cell s α β 2 0).card (cell s α β 2 1).card (cell s α β 2 2).card
  have hp1_eq : ∀ p ∈ D₂,
      pencilDualVal wCnt wPC wQ wC
        (cell s p.1 p.2 0 0).card (cell s p.1 p.2 1 0).card (cell s p.1 p.2 2 0).card
        (cell s p.1 p.2 0 1).card (cell s p.1 p.2 1 1).card (cell s p.1 p.2 2 1).card
        (cell s p.1 p.2 0 2).card (cell s p.1 p.2 1 2).card (cell s p.1 p.2 2 2).card =
      P0 p.2 p.1 := by
    intro ⟨α, β⟩ _; dsimp [P0]; simp only [cell_swap]
  have hp2_eq : ∀ p ∈ D₂,
      pencilDualVal wCnt wPC wQ wC
        (cell s p.1 p.2 0 0).card (cell s p.1 p.2 2 1).card (cell s p.1 p.2 1 2).card
        (cell s p.1 p.2 1 0).card (cell s p.1 p.2 0 1).card (cell s p.1 p.2 2 2).card
        (cell s p.1 p.2 2 0).card (cell s p.1 p.2 1 1).card (cell s p.1 p.2 0 2).card =
      P0 (p.1 + p.2) p.2 := by
    intro ⟨α, β⟩ _; dsimp [P0]
    simp only [cell_shear,
      show (0 : ZMod 3) - 0 = 0 by decide, show (0 : ZMod 3) - 1 = 2 by decide, show (0 : ZMod 3) -
        2 = 1 by decide,
      show (1 : ZMod 3) - 0 = 1 by decide, show (1 : ZMod 3) - 1 = 0 by decide, show (1 : ZMod 3) -
        2 = 2 by decide,
      show (2 : ZMod 3) - 0 = 2 by decide, show (2 : ZMod 3) - 1 = 1 by decide, show (2 : ZMod 3) -
        2 = 0 by decide]
  have hp3_eq : ∀ p ∈ D₂,
      pencilDualVal wCnt wPC wQ wC
        (cell s p.1 p.2 0 0).card (cell s p.1 p.2 1 1).card (cell s p.1 p.2 2 2).card
        (cell s p.1 p.2 1 0).card (cell s p.1 p.2 2 1).card (cell s p.1 p.2 0 2).card
        (cell s p.1 p.2 2 0).card (cell s p.1 p.2 0 1).card (cell s p.1 p.2 1 2).card =
      P0 (p.1 + (p.2 + p.2)) p.2 := by
    intro ⟨α, β⟩ _; dsimp [P0]
    simp only [cell_shear2,
      show (0 : ZMod 3) + 0 = 0 by decide, show (0 : ZMod 3) + 1 = 1 by decide, show (0 : ZMod 3) +
        2 = 2 by decide,
      show (1 : ZMod 3) + 0 = 1 by decide, show (1 : ZMod 3) + 1 = 2 by decide, show (1 : ZMod 3) +
        2 = 0 by decide,
      show (2 : ZMod 3) + 0 = 2 by decide, show (2 : ZMod 3) + 1 = 0 by decide, show (2 : ZMod 3) +
        2 = 1 by decide]
  have hZ_total : ∑ p ∈ D₂, gridDualVal wCnt wPC wQ wC
        (cell s p.1 p.2 0 0).card (cell s p.1 p.2 0 1).card (cell s p.1 p.2 0 2).card
        (cell s p.1 p.2 1 0).card (cell s p.1 p.2 1 1).card (cell s p.1 p.2 1 2).card
        (cell s p.1 p.2 2 0).card (cell s p.1 p.2 2 1).card (cell s p.1 p.2 2 2).card =
      4 * ∑ α ∈ D₁, ∑ β ∈ extDuals α, P0 α β := by
    unfold gridDualVal
    simp only [sum_add_distrib]
    rw [sum_congr rfl hp1_eq, sum_congr rfl hp2_eq, sum_congr rfl hp3_eq]
    dsimp [D₂]
    rw [sum_indepPairs_swap P0, sum_indepPairs_shear P0, sum_indepPairs_shear2 P0]
    rw [sum_indepPairs P0]
    dsimp [D₁]
    ring
  have hcancel :
      (∑ α ∈ D₁, coupledHyperplaneVal n yQ yC wCnt wPC wQ wC
        (fiber s α 0).card (fiber s α 1).card (fiber s α 2).card) +
      (4 * ∑ α ∈ D₁, ∑ β ∈ extDuals α, P0 α β) =
      yQ * ((3 ^ (n + 1) - 1 : ℤ) * (M : ℤ) ^ 2 + 2 * (3 ^ (n + 1) : ℤ) * (M : ℤ)) +
      yC * (2 * ((3 ^ (n + 2) : ℤ) * (M : ℤ) - (M : ℤ) ^ 3)) := by
    rw [mul_sum, ← sum_add_distrib]
    have hterm : ∀ α ∈ D₁,
        coupledHyperplaneVal n yQ yC wCnt wPC wQ wC
          (fiber s α 0).card (fiber s α 1).card (fiber s α 2).card +
        4 * ∑ β ∈ extDuals α, P0 α β =
        yQ * (fiberZ s α 0 ^ 2 + fiberZ s α 1 ^ 2 + fiberZ s α 2 ^ 2) +
        yC * phi3 (fiberZ s α 0) (fiberZ s α 1) (fiberZ s α 2) := by
      intro α hα
      dsimp [P0]
      rw [sum_extDuals_pencilDualVal hs wCnt wPC wQ wC (mem_erase.mp hα).1]
      unfold coupledHyperplaneVal fiberZ
      ring
    rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum]
    dsimp [D₁]
    rw [hyperplane_quadratic_sum s, hyperplane_cubic_sum hs, hcard]
  have hcomb := add_le_add hsumX hsumZ
  rw [hZ_total, hcancel] at hcomb
  dsimp [D₁, D₂] at hcomb
  rw [cast_card_nonZeroDuals (n + 1), cast_card_indepPairs n] at hcomb
  change ((3 ^ (n + 2) - 1 : ℤ) * muX +
    (3 ^ (n + 2) - 1 : ℤ) * (3 ^ (n + 2) - 3 : ℤ) * muZ ≤ _) at hcomb
  omega

private lemma fiber_double_zero {m : ℕ} (s : Finset (Point m)) (α : Point m) :
    fiber s (α + α) 0 = fiber s α 0 := by
  ext x; simp only [fiber, mem_filter, dot_add_left]
  constructor
  · rintro ⟨hx, h⟩; exact ⟨hx, (by decide : ∀ a : ZMod 3, a + a = 0 → a = 0) (dot α x) h⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, by rw [h]; decide⟩

private lemma fiber_double_one {m : ℕ} (s : Finset (Point m)) (α : Point m) :
    fiber s (α + α) 1 = fiber s α 2 := by
  ext x; simp only [fiber, mem_filter, dot_add_left]
  constructor
  · rintro ⟨hx, h⟩; exact ⟨hx, (by decide : ∀ a : ZMod 3, a + a = 1 → a = 2) (dot α x) h⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, by rw [h]; decide⟩

private lemma fiber_double_two {m : ℕ} (s : Finset (Point m)) (α : Point m) :
    fiber s (α + α) 2 = fiber s α 1 := by
  ext x; simp only [fiber, mem_filter, dot_add_left]
  constructor
  · rintro ⟨hx, h⟩; exact ⟨hx, (by decide : ∀ a : ZMod 3, a + a = 2 → a = 1) (dot α x) h⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, by rw [h]; decide⟩

-- Permuting parallel pencils and checking admissible arrays.

private lemma sort3_comm12 (a b c : ℕ) : sort3 b a c = sort3 a b c := by
  unfold sort3; repeat split_ifs <;> simp_all <;> omega

private lemma sort3_comm23 (a b c : ℕ) : sort3 a c b = sort3 a b c := by
  unfold sort3; repeat split_ifs <;> simp_all <;> omega

private lemma sort3_comm13 (a b c : ℕ) : sort3 c b a = sort3 a b c := by
  rw [sort3_comm12, sort3_comm23, sort3_comm12]

private lemma gridDualVal_swapR01 (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℕ) :
    gridDualVal wCnt wPC wQ wC c10 c11 c12 c00 c01 c02 c20 c21 c22 =
    gridDualVal wCnt wPC wQ wC c00 c01 c02 c10 c11 c12 c20 c21 c22 := by
  unfold gridDualVal pencilDualVal
  dsimp only
  rw [sort3_comm12 (c00 + c01 + c02) (c10 + c11 + c12) (c20 + c21 + c22)]
  have h10 : c10 + c00 + c20 = c00 + c10 + c20 := by omega
  have h11 : c11 + c01 + c21 = c01 + c11 + c21 := by omega
  have h12 : c12 + c02 + c22 = c02 + c12 + c22 := by omega
  have h20 : c10 + c21 + c02 = c10 + c21 + c02 := rfl
  have h21 : c00 + c11 + c22 = c00 + c11 + c22 := rfl
  have h22 : c20 + c01 + c12 = c20 + c01 + c12 := rfl
  rw [h10, h11, h12,
    sort3_comm12 (c00 + c11 + c22) (c10 + c21 + c02) (c20 + c01 + c12),
    sort3_comm12 (c00 + c21 + c12) (c10 + c01 + c22) (c20 + c11 + c02)]
  unfold crossCubic3x3 phi3
  ring

private lemma gridDualVal_swapR12 (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℕ) :
    gridDualVal wCnt wPC wQ wC c00 c01 c02 c20 c21 c22 c10 c11 c12 =
    gridDualVal wCnt wPC wQ wC c00 c01 c02 c10 c11 c12 c20 c21 c22 := by
  unfold gridDualVal pencilDualVal
  dsimp only
  rw [sort3_comm23 (c00 + c01 + c02) (c10 + c11 + c12) (c20 + c21 + c22)]
  have h10 : c00 + c20 + c10 = c00 + c10 + c20 := by omega
  have h11 : c01 + c21 + c11 = c01 + c11 + c21 := by omega
  have h12 : c02 + c22 + c12 = c02 + c12 + c22 := by omega
  have hd0 : c00 + c11 + c22 = c00 + c11 + c22 := rfl
  have hd1 : c20 + c01 + c12 = c20 + c01 + c12 := rfl
  have hd2 : c10 + c21 + c02 = c10 + c21 + c02 := rfl
  rw [h10, h11, h12,
    sort3_comm23 (c00 + c11 + c22) (c10 + c21 + c02) (c20 + c01 + c12),
    sort3_comm23 (c00 + c21 + c12) (c10 + c01 + c22) (c20 + c11 + c02)]
  unfold crossCubic3x3 phi3
  ring

private lemma gridDualVal_swapC01 (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℕ) :
    gridDualVal wCnt wPC wQ wC c01 c00 c02 c11 c10 c12 c21 c20 c22 =
    gridDualVal wCnt wPC wQ wC c00 c01 c02 c10 c11 c12 c20 c21 c22 := by
  unfold gridDualVal pencilDualVal
  dsimp only
  have hr0 : c01 + c00 + c02 = c00 + c01 + c02 := by omega
  have hr1 : c11 + c10 + c12 = c10 + c11 + c12 := by omega
  have hr2 : c21 + c20 + c22 = c20 + c21 + c22 := by omega
  have hp20 : c01 + c20 + c12 = c20 + c01 + c12 := by omega
  have hp21 : c11 + c00 + c22 = c00 + c11 + c22 := by omega
  have hp22 : c21 + c10 + c02 = c10 + c21 + c02 := by omega
  have hp30 : c01 + c10 + c22 = c10 + c01 + c22 := by omega
  have hp31 : c11 + c20 + c02 = c20 + c11 + c02 := by omega
  have hp32 : c21 + c00 + c12 = c00 + c21 + c12 := by omega
  rw [hr0, hr1, hr2, hp20, hp21, hp22, hp30, hp31, hp32,
    sort3_comm12 (c00 + c10 + c20) (c01 + c11 + c21) (c02 + c12 + c22),
    sort3_comm12 (c00 + c11 + c22) (c20 + c01 + c12) (c10 + c21 + c02),
    sort3_comm23 (c00 + c11 + c22) (c10 + c21 + c02) (c20 + c01 + c12),
    sort3_comm23 (c10 + c01 + c22) (c00 + c21 + c12) (c20 + c11 + c02),
    sort3_comm12 (c00 + c21 + c12) (c10 + c01 + c22) (c20 + c11 + c02)]
  unfold crossCubic3x3 phi3
  ring

private lemma gridDualVal_swapC12 (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℕ) :
    gridDualVal wCnt wPC wQ wC c00 c02 c01 c10 c12 c11 c20 c22 c21 =
    gridDualVal wCnt wPC wQ wC c00 c01 c02 c10 c11 c12 c20 c21 c22 := by
  unfold gridDualVal pencilDualVal
  dsimp only
  have hr0 : c00 + c02 + c01 = c00 + c01 + c02 := by omega
  have hr1 : c10 + c12 + c11 = c10 + c11 + c12 := by omega
  have hr2 : c20 + c22 + c21 = c20 + c21 + c22 := by omega
  have hp20 : c00 + c22 + c11 = c00 + c11 + c22 := by omega
  have hp21 : c10 + c02 + c21 = c10 + c21 + c02 := by omega
  have hp22 : c20 + c12 + c01 = c20 + c01 + c12 := by omega
  have hp30 : c00 + c12 + c21 = c00 + c21 + c12 := by omega
  have hp31 : c10 + c22 + c01 = c10 + c01 + c22 := by omega
  have hp32 : c20 + c02 + c11 = c20 + c11 + c02 := by omega
  rw [hr0, hr1, hr2, hp20, hp21, hp22, hp30, hp31, hp32,
    sort3_comm23 (c00 + c10 + c20) (c01 + c11 + c21) (c02 + c12 + c22)]
  unfold crossCubic3x3 phi3
  ring

private lemma all12_swapR01 (validLine : ℕ → ℕ → ℕ → Bool)
    (hsym : ∀ a b c : ℕ,
      validLine a b c = validLine a c b ∧ validLine a b c = validLine b a c ∧
      validLine a b c = validLine b c a ∧ validLine a b c = validLine c a b ∧
      validLine a b c = validLine c b a)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℕ)
    (h : all12LinesValid validLine c00 c01 c02 c10 c11 c12 c20 c21 c22 = true) :
    all12LinesValid validLine c10 c11 c12 c00 c01 c02 c20 c21 c22 = true := by
  unfold all12LinesValid at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  rw [← (hsym c00 c10 c20).2.1, ← (hsym c01 c11 c21).2.1, ← (hsym c02 c12 c22).2.1]
  tauto

private lemma all12_swapR12 (validLine : ℕ → ℕ → ℕ → Bool)
    (hsym : ∀ a b c : ℕ,
      validLine a b c = validLine a c b ∧ validLine a b c = validLine b a c ∧
      validLine a b c = validLine b c a ∧ validLine a b c = validLine c a b ∧
      validLine a b c = validLine c b a)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℕ)
    (h : all12LinesValid validLine c00 c01 c02 c10 c11 c12 c20 c21 c22 = true) :
    all12LinesValid validLine c00 c01 c02 c20 c21 c22 c10 c11 c12 = true := by
  unfold all12LinesValid at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  rw [← (hsym c00 c10 c20).1, ← (hsym c01 c11 c21).1, ← (hsym c02 c12 c22).1]
  tauto

private lemma all12_swapC01 (validLine : ℕ → ℕ → ℕ → Bool)
    (hsym : ∀ a b c : ℕ,
      validLine a b c = validLine a c b ∧ validLine a b c = validLine b a c ∧
      validLine a b c = validLine b c a ∧ validLine a b c = validLine c a b ∧
      validLine a b c = validLine c b a)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℕ)
    (h : all12LinesValid validLine c00 c01 c02 c10 c11 c12 c20 c21 c22 = true) :
    all12LinesValid validLine c01 c00 c02 c11 c10 c12 c21 c20 c22 = true := by
  unfold all12LinesValid at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  rw [← (hsym c00 c01 c02).2.1, ← (hsym c10 c11 c12).2.1, ← (hsym c20 c21 c22).2.1,
      ← (hsym c20 c01 c12).2.1, ← (hsym c00 c11 c22).2.1, ← (hsym c10 c21 c02).2.1,
      ← (hsym c10 c01 c22).2.1, ← (hsym c20 c11 c02).2.1, ← (hsym c00 c21 c12).2.1]
  tauto

private lemma all12_swapC12 (validLine : ℕ → ℕ → ℕ → Bool)
    (hsym : ∀ a b c : ℕ,
      validLine a b c = validLine a c b ∧ validLine a b c = validLine b a c ∧
      validLine a b c = validLine b c a ∧ validLine a b c = validLine c a b ∧
      validLine a b c = validLine c b a)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℕ)
    (h : all12LinesValid validLine c00 c01 c02 c10 c11 c12 c20 c21 c22 = true) :
    all12LinesValid validLine c00 c02 c01 c10 c12 c11 c20 c22 c21 = true := by
  unfold all12LinesValid at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  rw [← (hsym c00 c01 c02).1, ← (hsym c10 c11 c12).1, ← (hsym c20 c21 c22).1,
      ← (hsym c00 c11 c22).1, ← (hsym c10 c21 c02).1, ← (hsym c20 c01 c12).1,
      ← (hsym c00 c21 c12).1, ← (hsym c10 c01 c22).1, ← (hsym c20 c11 c02).1]
  tauto

private def intBle : ℤ → ℤ → Bool
  | Int.ofNat a, Int.ofNat b => Nat.ble a b
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => true
  | Int.negSucc a, Int.negSucc b => Nat.ble b a

private lemma intBle_eq_true_iff (x y : ℤ) : intBle x y = true ↔ x ≤ y := by
  cases x <;> cases y <;> simp [intBle, Nat.ble_eq] <;> omega

private def sort3Fast (a b c : ℕ) : ℕ × ℕ × ℕ :=
  if Nat.ble a b then
    if Nat.ble b c then (a, b, c)
    else if Nat.ble a c then (a, c, b) else (c, a, b)
  else
    if Nat.ble a c then (b, a, c)
    else if Nat.ble b c then (b, c, a) else (c, b, a)

private lemma sort3Fast_eq (a b c : ℕ) : sort3Fast a b c = sort3 a b c := by
  unfold sort3Fast sort3
  by_cases hab : a ≤ b <;> by_cases hbc : b ≤ c <;> by_cases hac : a ≤ c <;>
    simp [hab, hbc, hac, Nat.ble_eq]

private def phi3Fast (a0 a1 a2 : ℕ) : ℤ :=
  let x0 := Int.ofNat a0
  let x1 := Int.ofNat a1
  let x2 := Int.ofNat a2
  let t0 := Int.sub (Int.sub (Int.mul 2 x0) x1) x2
  let t1 := Int.sub (Int.sub (Int.mul 2 x1) x0) x2
  let t2 := Int.sub (Int.sub (Int.mul 2 x2) x0) x1
  Int.mul (Int.mul t0 t1) t2

private lemma phi3Fast_eq (a0 a1 a2 : ℕ) : phi3Fast a0 a1 a2 = phi3 (a0 : ℤ) (a1 : ℤ) (a2 : ℤ) := by
  unfold phi3Fast phi3
  rfl

private def crossCubic3x3Fast (r00 r01 r02 r10 r11 r12 r20 r21 r22 : ℕ) : ℤ :=
  Int.ofNat (
    r00 * (r10 * r20 + r11 * r22 + r12 * r21) +
    r01 * (r10 * r22 + r11 * r21 + r12 * r20) +
    r02 * (r10 * r21 + r11 * r20 + r12 * r22)
  )

private lemma crossCubic3x3Fast_eq (r00 r01 r02 r10 r11 r12 r20 r21 r22 : ℕ) :
    crossCubic3x3Fast r00 r01 r02 r10 r11 r12 r20 r21 r22 =
    crossCubic3x3 (r00 : ℤ) (r01 : ℤ) (r02 : ℤ) (r10 : ℤ) (r11 : ℤ) (r12 : ℤ) (r20 : ℤ) (r21 : ℤ)
      (r22 : ℤ) := by
  unfold crossCubic3x3Fast crossCubic3x3
  rw [Int.ofNat_eq_natCast]
  push_cast
  ring

private def pencilDualValFast (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (r00 r01 r02 r10 r11 r12 r20 r21 r22 : ℕ) : ℤ :=
  let a0 := r00 + r01 + r02
  let a1 := r10 + r11 + r12
  let a2 := r20 + r21 + r22
  let T := sort3Fast a0 a1 a2
  let q0 := Int.ofNat (r00 * r00 + r01 * r01 + r02 * r02)
  let q1 := Int.ofNat (r10 * r10 + r11 * r11 + r12 * r12)
  let q2 := Int.ofNat (r20 * r20 + r21 * r21 + r22 * r22)
  Int.add
    (Int.add
      (Int.add (wCnt T) (Int.mul (wPC T) (crossCubic3x3Fast r00 r01 r02 r10 r11 r12 r20 r21 r22)))
      (Int.add (Int.mul (wQ T a0) q0) (Int.mul (wC T a0) (phi3Fast r00 r01 r02))))
    (Int.add
      (Int.add (Int.mul (wQ T a1) q1) (Int.mul (wC T a1) (phi3Fast r10 r11 r12)))
      (Int.add (Int.mul (wQ T a2) q2) (Int.mul (wC T a2) (phi3Fast r20 r21 r22))))

private lemma pencilDualValFast_eq (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (r00 r01 r02 r10 r11 r12 r20 r21 r22 : ℕ) :
    pencilDualValFast wCnt wPC wQ wC r00 r01 r02 r10 r11 r12 r20 r21 r22 =
    pencilDualVal wCnt wPC wQ wC r00 r01 r02 r10 r11 r12 r20 r21 r22 := by
  unfold pencilDualValFast pencilDualVal
  dsimp only
  rw [sort3Fast_eq, crossCubic3x3Fast_eq, phi3Fast_eq, phi3Fast_eq, phi3Fast_eq]
  change (wCnt (sort3 (r00 + r01 + r02) (r10 + r11 + r12) (r20 + r21 + r22)) +
      wPC (sort3 (r00 + r01 + r02) (r10 + r11 + r12) (r20 + r21 + r22)) *
        crossCubic3x3 ↑r00 ↑r01 ↑r02 ↑r10 ↑r11 ↑r12 ↑r20 ↑r21 ↑r22 +
      (wQ (sort3 (r00 + r01 + r02) (r10 + r11 + r12) (r20 + r21 + r22)) (r00 + r01 + r02) *
          ↑(r00 * r00 + r01 * r01 + r02 * r02) +
        wC (sort3 (r00 + r01 + r02) (r10 + r11 + r12) (r20 + r21 + r22)) (r00 + r01 + r02) *
          phi3 ↑r00 ↑r01 ↑r02)) +
      (wQ (sort3 (r00 + r01 + r02) (r10 + r11 + r12) (r20 + r21 + r22)) (r10 + r11 + r12) *
          ↑(r10 * r10 + r11 * r11 + r12 * r12) +
        wC (sort3 (r00 + r01 + r02) (r10 + r11 + r12) (r20 + r21 + r22)) (r10 + r11 + r12) *
          phi3 ↑r10 ↑r11 ↑r12 +
      (wQ (sort3 (r00 + r01 + r02) (r10 + r11 + r12) (r20 + r21 + r22)) (r20 + r21 + r22) *
          ↑(r20 * r20 + r21 * r21 + r22 * r22) +
        wC (sort3 (r00 + r01 + r02) (r10 + r11 + r12) (r20 + r21 + r22)) (r20 + r21 + r22) *
          phi3 ↑r20 ↑r21 ↑r22)) = _
  push_cast
  ring

private def gridDualValFast (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℕ) : ℤ :=
  Int.add
    (Int.add
      (pencilDualValFast wCnt wPC wQ wC c00 c01 c02 c10 c11 c12 c20 c21 c22)
      (pencilDualValFast wCnt wPC wQ wC c00 c10 c20 c01 c11 c21 c02 c12 c22))
    (Int.add
      (pencilDualValFast wCnt wPC wQ wC c00 c21 c12 c10 c01 c22 c20 c11 c02)
      (pencilDualValFast wCnt wPC wQ wC c00 c11 c22 c10 c21 c02 c20 c01 c12))

private lemma gridDualValFast_eq (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℕ) :
    gridDualValFast wCnt wPC wQ wC c00 c01 c02 c10 c11 c12 c20 c21 c22 =
    gridDualVal wCnt wPC wQ wC c00 c01 c02 c10 c11 c12 c20 c21 c22 := by
  unfold gridDualValFast gridDualVal
  change (pencilDualValFast wCnt wPC wQ wC c00 c01 c02 c10 c11 c12 c20 c21 c22 +
      pencilDualValFast wCnt wPC wQ wC c00 c10 c20 c01 c11 c21 c02 c12 c22) +
    (pencilDualValFast wCnt wPC wQ wC c00 c21 c12 c10 c01 c22 c20 c11 c02 +
      pencilDualValFast wCnt wPC wQ wC c00 c11 c22 c10 c21 c02 c20 c01 c12) = _
  rw [pencilDualValFast_eq, pencilDualValFast_eq, pencilDualValFast_eq, pencilDualValFast_eq]
  ring

private def natMax (a b : ℕ) : ℕ := if Nat.ble a b then b else a

private def natMin (a b : ℕ) : ℕ := if Nat.ble a b then a else b

private lemma natMax_eq (a b : ℕ) : natMax a b = max a b := by
  unfold natMax; by_cases h : a ≤ b <;> simp [h, Nat.ble_eq, max_def]

private lemma natMin_eq (a b : ℕ) : natMin a b = min a b := by
  unfold natMin; by_cases h : a ≤ b <;> simp [h, Nat.ble_eq, min_def]

private def checkGridsSymClamped (R₁ R₂ M : ℕ)
    (validLine : ℕ → ℕ → ℕ → Bool)
    (sortedPencils : List (ℕ × ℕ × ℕ))
    (sortedRowsBySum rowsBySum : ℕ → List (ℕ × ℕ × ℕ))
    (muZ : ℤ)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ)
    (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ) : Bool :=
  let minL := M - 2 * R₁
  sortedPencils.all fun (a0, a1, a2) =>
    (sortedRowsBySum a0).all fun (c00, c01, c02) =>
      (rowsBySum a1).all fun (c10, c11, c12) =>
        let s20a := c00 + c10; let s20b := c02 + c11; let s20c := c01 + c12
        let s21a := c01 + c11; let s21b := c00 + c12; let s21c := c02 + c10
        let s22a := c02 + c12; let s22b := c01 + c10; let s22c := c00 + c11
        if Nat.ble s20a R₁ && Nat.ble s20b R₁ && Nat.ble s20c R₁ &&
           Nat.ble s21a R₁ && Nat.ble s21b R₁ && Nat.ble s21c R₁ &&
           Nat.ble s22a R₁ && Nat.ble s22b R₁ && Nat.ble s22c R₁ then
          let lo0 := natMax (minL - s20a) (natMax (minL - s20b) (minL - s20c))
          let hi0 := natMin R₂ (natMin (R₁ - s20a) (natMin (R₁ - s20b) (R₁ - s20c)))
          let lo1 := natMax (minL - s21a) (natMax (minL - s21b) (minL - s21c))
          let hi1 := natMin R₂ (natMin (R₁ - s21a) (natMin (R₁ - s21b) (R₁ - s21c)))
          let lo2 := natMax (minL - s22a) (natMax (minL - s22b) (minL - s22c))
          let hi2 := natMin R₂ (natMin (R₁ - s22a) (natMin (R₁ - s22b) (R₁ - s22c)))
          if Nat.ble lo0 hi0 && Nat.ble lo1 hi1 && Nat.ble lo2 hi2 &&
             Nat.ble (lo0 + lo1 + lo2) a2 && Nat.ble a2 (hi0 + hi1 + hi2) then
            let c20Lo := natMax lo0 (a2 - hi1 - hi2)
            let c20Hi := natMin hi0 (a2 - lo1 - lo2)
            (List.range' c20Lo (c20Hi + 1 - c20Lo)).all fun c20 =>
              if validLine c00 c10 c20 && validLine c02 c11 c20 && validLine c01 c12 c20 then
                let rem := a2 - c20
                let c21Lo := natMax lo1 (rem - hi2)
                let c21Hi := natMin hi1 (rem - lo2)
                (List.range' c21Lo (c21Hi + 1 - c21Lo)).all fun c21 =>
                  let c22 := rem - c21
                  if validLine c20 c21 c22 &&
                     validLine c01 c11 c21 && validLine c02 c12 c22 &&
                     validLine c00 c12 c21 && validLine c01 c10 c22 &&
                     validLine c00 c11 c22 && validLine c02 c10 c21 then
                    intBle muZ (gridDualValFast wCnt wPC wQ wC c00 c01 c02 c10 c11 c12 c20 c21 c22)
                  else true
              else true
          else true
        else true

private theorem gridDualVal_ge_of_checkGridsSymClamped {R₁ R₂ M : ℕ}
    (validLine : ℕ → ℕ → ℕ → Bool)
    (hsym : ∀ a b c : ℕ,
      validLine a b c = validLine a c b ∧ validLine a b c = validLine b a c ∧
      validLine a b c = validLine b c a ∧ validLine a b c = validLine c a b ∧
      validLine a b c = validLine c b a)
    (hLineSum : ∀ c0 c1 c2 : Fin (R₂ + 1),
      validLine c0.val c1.val c2.val = true → c0.val + c1.val + c2.val ≤ R₁)
    (sortedPencils : List (ℕ × ℕ × ℕ))
    (sortedRowsBySum rowsBySum : ℕ → List (ℕ × ℕ × ℕ))
    (hSortedPencils : ∀ a0 a1 a2 : Fin (R₁ + 1),
      a0.val ≤ a1.val → a1.val ≤ a2.val → a0.val + a1.val + a2.val = M →
      (a0.val, a1.val, a2.val) ∈ sortedPencils)
    (hSortedRows : ∀ c0 c1 c2 : Fin (R₂ + 1),
      c0.val ≤ c1.val → c1.val ≤ c2.val → validLine c0.val c1.val c2.val = true →
      (c0.val, c1.val, c2.val) ∈ sortedRowsBySum (c0.val + c1.val + c2.val))
    (hRows : ∀ c0 c1 c2 : Fin (R₂ + 1),
      validLine c0.val c1.val c2.val = true →
      (c0.val, c1.val, c2.val) ∈ rowsBySum (c0.val + c1.val + c2.val))
    (muZ : ℤ)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ)
    (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (hcheck : checkGridsSymClamped R₁ R₂ M validLine sortedPencils sortedRowsBySum rowsBySum muZ
      wCnt wPC wQ wC = true)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : Fin (R₂ + 1))
    (hsum : (c00.val + c01.val + c02.val) + (c10.val + c11.val + c12.val) + (c20.val + c21.val +
      c22.val) = M)
    (h12 : all12LinesValid validLine c00.val c01.val c02.val c10.val c11.val c12.val c20.val
      c21.val c22.val = true) :
    muZ ≤ gridDualVal wCnt wPC wQ wC c00.val c01.val c02.val c10.val c11.val c12.val c20.val
      c21.val c22.val := by
  have hnorm : ∀ (x00 x01 x02 x10 x11 x12 x20 x21 x22 : Fin (R₂ + 1)),
      (x00.val + x01.val + x02.val) ≤ (x10.val + x11.val + x12.val) →
      (x10.val + x11.val + x12.val) ≤ (x20.val + x21.val + x22.val) →
      x00.val ≤ x01.val → x01.val ≤ x02.val →
      (x00.val + x01.val + x02.val) + (x10.val + x11.val + x12.val) + (x20.val + x21.val + x22.val)
        = M →
      all12LinesValid validLine x00.val x01.val x02.val x10.val x11.val x12.val x20.val x21.val
        x22.val = true →
      muZ ≤ gridDualVal wCnt wPC wQ wC x00.val x01.val x02.val x10.val x11.val x12.val x20.val
        x21.val x22.val := by
    intro x00 x01 x02 x10 x11 x12 x20 x21 x22 hr01 hr12 hc01 hc12 hxsum hx12
    have hx12' := hx12; unfold all12LinesValid at hx12'; simp only [Bool.and_eq_true] at hx12'
    rcases hx12' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨vl_r0, vl_r1⟩, vl_r2⟩, vl_c0⟩, vl_c1⟩, vl_c2⟩, vl_d0⟩, vl_d1⟩,
      vl_d2⟩, vl_g0⟩, vl_g1⟩, vl_g2⟩
    have ha0_le := hLineSum x00 x01 x02 vl_r0
    have ha1_le := hLineSum x10 x11 x12 vl_r1
    have ha2_le := hLineSum x20 x21 x22 vl_r2
    have hc0_le := hLineSum x00 x10 x20 vl_c0
    have hc1_le := hLineSum x01 x11 x21 vl_c1
    have hc2_le := hLineSum x02 x12 x22 vl_c2
    have hd0_le := hLineSum x00 x21 x12 vl_d0
    have hd1_le := hLineSum x10 x01 x22 vl_d1
    have hd2_le := hLineSum x20 x11 x02 vl_d2
    have hg0_le := hLineSum x00 x11 x22 vl_g0
    have hg1_le := hLineSum x10 x21 x02 vl_g1
    have hg2_le := hLineSum x20 x01 x12 vl_g2
    let f0 : Fin (R₁ + 1) := ⟨x00.val + x01.val + x02.val, Nat.lt_succ_of_le ha0_le⟩
    let f1 : Fin (R₁ + 1) := ⟨x10.val + x11.val + x12.val, Nat.lt_succ_of_le ha1_le⟩
    let f2 : Fin (R₁ + 1) := ⟨x20.val + x21.val + x22.val, Nat.lt_succ_of_le ha2_le⟩
    have hmp := hSortedPencils f0 f1 f2 hr01 hr12 hxsum
    have hmr0 := hSortedRows x00 x01 x02 hc01 hc12 vl_r0
    have hmr1 := hRows x10 x11 x12 vl_r1
    unfold checkGridsSymClamped at hcheck
    have s1 := (List.all_eq_true.mp hcheck) (f0.val, f1.val, f2.val) hmp
    have s2 := (List.all_eq_true.mp s1) (x00.val, x01.val, x02.val) hmr0
    have s3 := (List.all_eq_true.mp s2) (x10.val, x11.val, x12.val) hmr1
    dsimp only [f0, f1, f2] at s3
    simp only [natMax_eq, natMin_eq] at s3
    have hcond1 : (Nat.ble (x00.val + x10.val) R₁ && Nat.ble (x02.val + x11.val) R₁ && Nat.ble
      (x01.val + x12.val) R₁ &&
        Nat.ble (x01.val + x11.val) R₁ && Nat.ble (x00.val + x12.val) R₁ && Nat.ble (x02.val +
          x10.val) R₁ &&
        Nat.ble (x02.val + x12.val) R₁ && Nat.ble (x01.val + x10.val) R₁ && Nat.ble (x00.val +
          x11.val) R₁) = true := by
      simp only [Bool.and_eq_true, Nat.ble_eq]; omega
    simp only [hcond1, ↓reduceIte] at s3
    let minL := M - 2 * R₁
    let lo0 := max (minL - (x00.val + x10.val)) (max (minL - (x02.val + x11.val)) (minL - (x01.val
      + x12.val)))
    let hi0 := min R₂ (min (R₁ - (x00.val + x10.val)) (min (R₁ - (x02.val + x11.val)) (R₁ -
      (x01.val + x12.val))))
    let lo1 := max (minL - (x01.val + x11.val)) (max (minL - (x00.val + x12.val)) (minL - (x02.val
      + x10.val)))
    let hi1 := min R₂ (min (R₁ - (x01.val + x11.val)) (min (R₁ - (x00.val + x12.val)) (R₁ -
      (x02.val + x10.val))))
    let lo2 := max (minL - (x02.val + x12.val)) (max (minL - (x01.val + x10.val)) (minL - (x00.val
      + x11.val)))
    let hi2 := min R₂ (min (R₁ - (x02.val + x12.val)) (min (R₁ - (x01.val + x10.val)) (R₁ -
      (x00.val + x11.val))))
    have hx20_lo : lo0 ≤ x20.val := by
      dsimp [lo0, minL]; simp only [Nat.max_le]; omega
    have hx20_hi : x20.val ≤ hi0 := by
      have := x20.isLt; dsimp [hi0]; simp only [Nat.le_min]; omega
    have hx21_lo : lo1 ≤ x21.val := by
      dsimp [lo1, minL]; simp only [Nat.max_le]; omega
    have hx21_hi : x21.val ≤ hi1 := by
      have := x21.isLt; dsimp [hi1]; simp only [Nat.le_min]; omega
    have hx22_lo : lo2 ≤ x22.val := by
      dsimp [lo2, minL]; simp only [Nat.max_le]; omega
    have hx22_hi : x22.val ≤ hi2 := by
      have := x22.isLt; dsimp [hi2]; simp only [Nat.le_min]; omega
    have hcond2 : (Nat.ble lo0 hi0 && Nat.ble lo1 hi1 && Nat.ble lo2 hi2 &&
        Nat.ble (lo0 + lo1 + lo2) (x20.val + x21.val + x22.val) &&
        Nat.ble (x20.val + x21.val + x22.val) (hi0 + hi1 + hi2)) = true := by
      simp only [Bool.and_eq_true, Nat.ble_eq]; clear_value lo0 hi0 lo1 hi1 lo2 hi2; omega
    change (if (Nat.ble lo0 hi0 && Nat.ble lo1 hi1 && Nat.ble lo2 hi2 &&
        Nat.ble (lo0 + lo1 + lo2) (x20.val + x21.val + x22.val) &&
        Nat.ble (x20.val + x21.val + x22.val) (hi0 + hi1 + hi2)) = true
      then _ else true) = true at s3
    simp only [hcond2, ↓reduceIte] at s3
    let c20Lo := max lo0 (x20.val + x21.val + x22.val - hi1 - hi2)
    let c20Hi := min hi0 (x20.val + x21.val + x22.val - lo1 - lo2)
    have hc20_lo : c20Lo ≤ x20.val := by
      dsimp [c20Lo]; rw [Nat.max_le]; clear_value lo0 hi0 lo1 hi1 lo2 hi2; omega
    have hc20_hi : x20.val ≤ c20Hi := by
      dsimp [c20Hi]; rw [Nat.le_min]; clear_value lo0 hi0 lo1 hi1 lo2 hi2; omega
    have hmem20 : x20.val ∈ List.range' c20Lo (c20Hi + 1 - c20Lo) := by
      rw [List.mem_range']
      refine ⟨x20.val - c20Lo, ?_, ?_⟩ <;> (clear_value c20Lo c20Hi lo0 hi0 lo1 hi1 lo2 hi2; omega)
    have s4 := (List.all_eq_true.mp s3) x20.val hmem20
    have hv_d2 : validLine x02.val x11.val x20.val = true := by
      rw [← (hsym x20.val x11.val x02.val).2.2.2.2]; exact vl_d2
    have hv_g2 : validLine x01.val x12.val x20.val = true := by
      rw [← (hsym x20.val x01.val x12.val).2.2.1]; exact vl_g2
    have hv3 : (validLine x00.val x10.val x20.val && validLine x02.val x11.val x20.val && validLine
      x01.val x12.val x20.val) = true := by
      simp [vl_c0, hv_d2, hv_g2]
    simp only [hv3, ↓reduceIte] at s4
    let rem := x20.val + x21.val + x22.val - x20.val
    let c21Lo := max lo1 (rem - hi2)
    let c21Hi := min hi1 (rem - lo2)
    have hc21_lo : c21Lo ≤ x21.val := by
      dsimp [c21Lo, rem]; rw [Nat.max_le]; clear_value lo0 hi0 lo1 hi1 lo2 hi2; omega
    have hc21_hi : x21.val ≤ c21Hi := by
      dsimp [c21Hi, rem]; rw [Nat.le_min]; clear_value lo0 hi0 lo1 hi1 lo2 hi2; omega
    have hmem21 : x21.val ∈ List.range' c21Lo (c21Hi + 1 - c21Lo) := by
      rw [List.mem_range']
      refine ⟨x21.val - c21Lo, ?_, ?_⟩ <;>
        (clear_value c21Lo c21Hi rem lo0 hi0 lo1 hi1 lo2 hi2; omega)
    have s5 := (List.all_eq_true.mp s4) x21.val hmem21
    rw [show x20.val + x21.val + x22.val - x20.val - x21.val = x22.val by omega] at s5
    have hv_d0 : validLine x00.val x12.val x21.val = true := by
      rw [← (hsym x00.val x21.val x12.val).1]; exact vl_d0
    have hv_d1 : validLine x01.val x10.val x22.val = true := by
      rw [← (hsym x10.val x01.val x22.val).2.1]; exact vl_d1
    have hv_g1 : validLine x02.val x10.val x21.val = true := by
      rw [← (hsym x10.val x21.val x02.val).2.2.2.1]; exact vl_g1
    have hv7 : (validLine x20.val x21.val x22.val &&
        validLine x01.val x11.val x21.val && validLine x02.val x12.val x22.val &&
        validLine x00.val x12.val x21.val && validLine x01.val x10.val x22.val &&
        validLine x00.val x11.val x22.val && validLine x02.val x10.val x21.val) = true := by
      simp [vl_r2, vl_c1, vl_c2, hv_d0, hv_d1, vl_g0, hv_g1]
    simp only [hv7, ↓reduceIte] at s5
    rw [← gridDualValFast_eq]
    exact (intBle_eq_true_iff _ _).mp s5
  have hrow_sorted : ∀ (y00 y01 y02 y10 y11 y12 y20 y21 y22 : Fin (R₂ + 1)),
      (y00.val + y01.val + y02.val) ≤ (y10.val + y11.val + y12.val) →
      (y10.val + y11.val + y12.val) ≤ (y20.val + y21.val + y22.val) →
      (y00.val + y01.val + y02.val) + (y10.val + y11.val + y12.val) + (y20.val + y21.val + y22.val)
        = M →
      all12LinesValid validLine y00.val y01.val y02.val y10.val y11.val y12.val y20.val y21.val
        y22.val = true →
      muZ ≤ gridDualVal wCnt wPC wQ wC y00.val y01.val y02.val y10.val y11.val y12.val y20.val
        y21.val y22.val := by
    intro y00 y01 y02 y10 y11 y12 y20 y21 y22 hr01 hr12 hysum hy12
    by_cases h01 : y00.val ≤ y01.val
    · by_cases h12' : y01.val ≤ y02.val
      · exact hnorm y00 y01 y02 y10 y11 y12 y20 y21 y22 hr01 hr12 h01 h12' hysum hy12
      · by_cases h02 : y00.val ≤ y02.val
        · rw [← gridDualVal_swapC12]
          exact hnorm y00 y02 y01 y10 y12 y11 y20 y22 y21 (by omega) (by omega) h02 (by omega) (by
            omega)
            (all12_swapC12 validLine hsym _ _ _ _ _ _ _ _ _ hy12)
        · rw [← gridDualVal_swapC12, ← gridDualVal_swapC01]
          exact hnorm y02 y00 y01 y12 y10 y11 y22 y20 y21 (by omega) (by omega) (by omega) h01 (by
            omega)
            (all12_swapC01 validLine hsym _ _ _ _ _ _ _ _ _ (all12_swapC12 validLine hsym _ _ _ _ _
              _ _ _ _ hy12))
    · by_cases h02 : y00.val ≤ y02.val
      · rw [← gridDualVal_swapC01]
        exact hnorm y01 y00 y02 y11 y10 y12 y21 y20 y22 (by omega) (by omega) (by omega) h02 (by
          omega)
          (all12_swapC01 validLine hsym _ _ _ _ _ _ _ _ _ hy12)
      · by_cases h12' : y01.val ≤ y02.val
        · rw [← gridDualVal_swapC01, ← gridDualVal_swapC12]
          exact hnorm y01 y02 y00 y11 y12 y10 y21 y22 y20 (by omega) (by omega) h12' (by omega) (by
            omega)
            (all12_swapC12 validLine hsym _ _ _ _ _ _ _ _ _ (all12_swapC01 validLine hsym _ _ _ _ _
              _ _ _ _ hy12))
        · rw [← gridDualVal_swapC01, ← gridDualVal_swapC12, ← gridDualVal_swapC01]
          exact hnorm y02 y01 y00 y12 y11 y10 y22 y21 y20 (by omega) (by omega) (by omega) (by
            omega) (by omega)
            (all12_swapC01 validLine hsym _ _ _ _ _ _ _ _ _
              (all12_swapC12 validLine hsym _ _ _ _ _ _ _ _ _
                (all12_swapC01 validLine hsym _ _ _ _ _ _ _ _ _ hy12)))
  let s0 := c00.val + c01.val + c02.val
  let s1 := c10.val + c11.val + c12.val
  let s2 := c20.val + c21.val + c22.val
  by_cases hr01 : s0 ≤ s1
  · by_cases hr12 : s1 ≤ s2
    · exact hrow_sorted c00 c01 c02 c10 c11 c12 c20 c21 c22 hr01 hr12 hsum h12
    · by_cases hr02 : s0 ≤ s2
      · rw [← gridDualVal_swapR12]
        exact hrow_sorted c00 c01 c02 c20 c21 c22 c10 c11 c12 hr02 (by omega) (by omega)
          (all12_swapR12 validLine hsym _ _ _ _ _ _ _ _ _ h12)
      · rw [← gridDualVal_swapR12, ← gridDualVal_swapR01]
        exact hrow_sorted c20 c21 c22 c00 c01 c02 c10 c11 c12 (by omega) hr01 (by omega)
          (all12_swapR01 validLine hsym _ _ _ _ _ _ _ _ _ (all12_swapR12 validLine hsym _ _ _ _ _ _
            _ _ _ h12))
  · by_cases hr02 : s0 ≤ s2
    · rw [← gridDualVal_swapR01]
      exact hrow_sorted c10 c11 c12 c00 c01 c02 c20 c21 c22 (by omega) hr02 (by omega)
        (all12_swapR01 validLine hsym _ _ _ _ _ _ _ _ _ h12)
    · by_cases hr12 : s1 ≤ s2
      · rw [← gridDualVal_swapR01, ← gridDualVal_swapR12]
        exact hrow_sorted c10 c11 c12 c20 c21 c22 c00 c01 c02 hr12 (by omega) (by omega)
          (all12_swapR12 validLine hsym _ _ _ _ _ _ _ _ _ (all12_swapR01 validLine hsym _ _ _ _ _ _
            _ _ _ h12))
      · rw [← gridDualVal_swapR01, ← gridDualVal_swapR12, ← gridDualVal_swapR01]
        exact hrow_sorted c20 c21 c22 c10 c11 c12 c00 c01 c02 (by omega) (by omega) (by omega)
          (all12_swapR01 validLine hsym _ _ _ _ _ _ _ _ _
            (all12_swapR12 validLine hsym _ _ _ _ _ _ _ _ _
              (all12_swapR01 validLine hsym _ _ _ _ _ _ _ _ _ h12)))

-- Radix-three encoding of the lower-bound witness.

private def encodePoint : {m : ℕ} → Point m → ℕ
  | 0, _ => 0
  | _ + 1, x => (x 0).val + 3 * encodePoint (fun i => x i.succ)

private def decodePoint : {m : ℕ} → ℕ → Point m
  | 0, _, i => Fin.elim0 i
  | _ + 1, k, i => Fin.cases (k : ZMod 3) (fun j => decodePoint (k / 3) j) i

private lemma encode_decode : ∀ {m : ℕ} {k : ℕ}, k < 3 ^ m → encodePoint (decodePoint (m := m) k) =
  k
  | 0, k, hk => by simp [encodePoint]; omega
  | m' + 1, k, hk => by
    simp only [encodePoint, decodePoint, Fin.cases_zero]
    have hsucc : (fun i : Fin m' =>
        Fin.cases (motive := fun _ => ZMod 3) (k : ZMod 3) (fun j : Fin m' => decodePoint (m := m')
          (k / 3) j) i.succ) =
        decodePoint (m := m') (k / 3) := by funext j; simp
    rw [hsucc, encode_decode (m := m') (by rw [pow_succ'] at hk; omega)]
    have hmod : ((k : ZMod 3)).val = k % 3 := ZMod.val_natCast (n := 3) k
    rw [hmod]
    omega

private lemma nat_beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases h' : Nat.beq a b
  · rfl
  · exact absurd (Nat.beq_eq.mp h') h

private def thirdBase3 : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | m + 1, a, b => (6 - a % 3 - b % 3) % 3 + 3 * thirdBase3 m (a / 3) (b / 3)

private lemma encode_neg_add : ∀ {m : ℕ} (x y : Point m),
    encodePoint (-(x + y)) = thirdBase3 m (encodePoint x) (encodePoint y)
  | 0, _, _ => rfl
  | m + 1, x, y => by
    simp only [encodePoint, thirdBase3]
    have hx0 : (x 0).val < 3 := ZMod.val_lt (x 0)
    have hy0 : (y 0).val < 3 := ZMod.val_lt (y 0)
    have hmod_x : ((x 0).val + 3 * encodePoint (fun i : Fin m => x i.succ)) % 3 = (x 0).val := by
      omega
    have hdiv_x : ((x 0).val + 3 * encodePoint (fun i : Fin m => x i.succ)) / 3 = encodePoint (fun
      i : Fin m => x i.succ) := by omega
    have hmod_y : ((y 0).val + 3 * encodePoint (fun i : Fin m => y i.succ)) % 3 = (y 0).val := by
      omega
    have hdiv_y : ((y 0).val + 3 * encodePoint (fun i : Fin m => y i.succ)) / 3 = encodePoint (fun
      i : Fin m => y i.succ) := by omega
    rw [hmod_x, hdiv_x, hmod_y, hdiv_y]
    have h0 : ((-(x + y)) 0).val = (6 - (x 0).val - (y 0).val) % 3 :=
      (by decide : ∀ u v : ZMod 3, (-(u + v)).val = (6 - u.val - v.val) % 3) (x 0) (y 0)
    have htail : (fun i : Fin m => (-(x + y)) i.succ) =
        -((fun i : Fin m => x i.succ) + (fun i : Fin m => y i.succ)) := rfl
    rw [h0, htail, encode_neg_add (fun i : Fin m => x i.succ) (fun i : Fin m => y i.succ)]

private def isStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.ble (a + 1) b && isStrictSorted (b :: rest)

private lemma strictSorted_imp_forall_gt : ∀ {l : List ℕ} {a : ℕ},
    isStrictSorted (a :: l) = true → ∀ x ∈ l, a < x
  | [], _, _, _, hx => by cases hx
  | b :: rest, a, hs, x, hx => by
    simp only [isStrictSorted, Bool.and_eq_true, Nat.ble_eq] at hs
    rcases List.mem_cons.mp hx with rfl | hrest
    · omega
    · exact Nat.lt_trans (by omega) (strictSorted_imp_forall_gt hs.2 x hrest)

private lemma strictSorted_nodup : ∀ {l : List ℕ}, isStrictSorted l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: rest, hs => by
    have hgt := strictSorted_imp_forall_gt hs
    simp only [isStrictSorted, Bool.and_eq_true, Nat.ble_eq] at hs
    refine List.nodup_cons.mpr ⟨fun hmem => Nat.lt_irrefl a (hgt a hmem), strictSorted_nodup hs.2⟩

private theorem lowerBound_of_pts (m L : ℕ) (inSet : ℕ → Bool) (pts : List ℕ)
    (hlen : pts.length = L)
    (hsort : isStrictSorted pts = true)
    (hvalid : (pts.all fun k => Nat.ble (k + 1) (3 ^ m) && inSet k) = true)
    (hcap : (pts.all fun a => pts.all fun b =>
      if Nat.beq a b then true else !(inSet (thirdBase3 m a b))) = true) :
    LowerBound m L := by
  let s : Finset (Point m) := (pts.map (decodePoint (m := m))).toFinset
  have hvalid' : ∀ k ∈ pts, k < 3 ^ m ∧ inSet k = true := by
    intro k hk
    have h := (List.all_eq_true.mp hvalid) k hk
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    exact ⟨by omega, h.2⟩
  have hnodup_map : (pts.map (decodePoint (m := m))).Nodup := by
    rw [List.nodup_map_iff_inj_on (strictSorted_nodup hsort)]
    intro a ha b hb heq
    have ea := encode_decode (hvalid' a ha).1
    have eb := encode_decode (hvalid' b hb).1
    rw [← ea, ← eb, heq]
  have hcard : s.card = L := by
    dsimp [s]
    rw [List.toFinset_card_of_nodup hnodup_map, List.length_map, hlen]
  refine ⟨s, ?_, by omega⟩
  intro x hx y hy z hz hxy _ _ hsum
  dsimp [s] at hx hy hz
  rw [List.mem_toFinset, List.mem_map] at hx hy hz
  rcases hx with ⟨a, ha, rfl⟩
  rcases hy with ⟨b, hb, rfl⟩
  rcases hz with ⟨c, hc, hcz⟩
  have hab : a ≠ b := fun e => hxy (by rw [e])
  have hz_eq : decodePoint (m := m) c = -(decodePoint a + decodePoint b) := by
    rw [hcz]
    funext i
    have hi := congrFun hsum i
    simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hi ⊢
    exact (by decide : ∀ u v w : ZMod 3, u + v + w = 0 → w = -(u + v)) _ _ _ hi
  have hc_eq : c = thirdBase3 m a b := by
    calc c = encodePoint (decodePoint (m := m) c) := (encode_decode (hvalid' c hc).1).symm
      _ = encodePoint (-(decodePoint (m := m) a + decodePoint (m := m) b)) := by rw [hz_eq]
      _ = thirdBase3 m (encodePoint (decodePoint (m := m) a)) (encodePoint (decodePoint (m := m)
        b)) :=
            encode_neg_add _ _
      _ = thirdBase3 m a b := by rw [encode_decode (hvalid' a ha).1, encode_decode (hvalid' b hb).1]
  have h1 := (List.all_eq_true.mp hcap) a ha
  have h2 := (List.all_eq_true.mp h1) b hb
  have hbeq : Nat.beq a b = false := nat_beq_false_of_ne hab
  rw [hbeq] at h2
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at h2
  have hc_mask := (hvalid' c hc).2
  rw [hc_eq, h2] at hc_mask
  cases hc_mask

-- Arithmetic certificate checks and their soundness.

private def coupledHyperplaneValFast (n : ℕ) (yQ yC : ℤ)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (a0 a1 a2 : ℕ) : ℤ :=
  let T := sort3Fast a0 a1 a2
  let p3n := 3 ^ n
  let p3n1 := 3 ^ (n + 1)
  let d1 := Int.ofNat (p3n1 - 1)
  let d0 := Int.ofNat (p3n - 1)
  let q_sum := Int.ofNat (a0 * a0 + a1 * a1 + a2 * a2)
  let term0 := Int.mul d1 (wCnt T)
  let termPC := Int.mul (Int.mul d0 (Int.ofNat (a0 * a1 * a2))) (wPC T)
  let bq (a : ℕ) : ℤ := Int.ofNat ((p3n - 1) * a * a + 2 * p3n * a)
  let bc (a : ℕ) : ℤ := Int.mul 2 (Int.sub (Int.ofNat (p3n1 * a)) (Int.ofNat (a * a * a)))
  let cpl := Int.add
    (Int.add (Int.add term0 termPC)
             (Int.add (Int.mul (wQ T a0) (bq a0)) (Int.mul (wC T a0) (bc a0))))
    (Int.add (Int.add (Int.mul (wQ T a1) (bq a1)) (Int.mul (wC T a1) (bc a1)))
             (Int.add (Int.mul (wQ T a2) (bq a2)) (Int.mul (wC T a2) (bc a2))))
  Int.sub (Int.add (Int.mul yQ q_sum) (Int.mul yC (phi3Fast a0 a1 a2))) (Int.mul 12 cpl)

private lemma coupledHyperplaneValFast_eq (n : ℕ) (yQ yC : ℤ)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (a0 a1 a2 : ℕ) :
    coupledHyperplaneValFast n yQ yC wCnt wPC wQ wC a0 a1 a2 =
    coupledHyperplaneVal n yQ yC wCnt wPC wQ wC a0 a1 a2 := by
  unfold coupledHyperplaneValFast coupledHyperplaneVal
  dsimp only
  rw [sort3Fast_eq, phi3Fast_eq]
  have h3n : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  have h3n1 : 1 ≤ 3 ^ (n + 1) := Nat.one_le_pow (n + 1) 3 (by decide)
  change (yQ * Int.ofNat (a0 * a0 + a1 * a1 + a2 * a2) + yC * phi3 ↑a0 ↑a1 ↑a2) -
    12 * (((Int.ofNat (3 ^ (n + 1) - 1) * wCnt (sort3 a0 a1 a2) +
            Int.ofNat (3 ^ n - 1) * Int.ofNat (a0 * a1 * a2) * wPC (sort3 a0 a1 a2)) +
           (wQ (sort3 a0 a1 a2) a0 * Int.ofNat ((3 ^ n - 1) * a0 * a0 + 2 * 3 ^ n * a0) +
            wC (sort3 a0 a1 a2) a0 * (2 * (Int.ofNat (3 ^ (n + 1) * a0) - Int.ofNat (a0 * a0 *
              a0))))) +
          ((wQ (sort3 a0 a1 a2) a1 * Int.ofNat ((3 ^ n - 1) * a1 * a1 + 2 * 3 ^ n * a1) +
            wC (sort3 a0 a1 a2) a1 * (2 * (Int.ofNat (3 ^ (n + 1) * a1) - Int.ofNat (a1 * a1 *
              a1)))) +
           (wQ (sort3 a0 a1 a2) a2 * Int.ofNat ((3 ^ n - 1) * a2 * a2 + 2 * 3 ^ n * a2) +
            wC (sort3 a0 a1 a2) a2 * (2 * (Int.ofNat (3 ^ (n + 1) * a2) - Int.ofNat (a2 * a2 *
              a2)))))) = _
  simp only [Int.ofNat_eq_natCast]
  push_cast [h3n, h3n1]
  ring

private lemma coupledHyperplaneVal_comm12 (n : ℕ) (yQ yC : ℤ)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ) (a b c : ℕ) :
    coupledHyperplaneVal n yQ yC wCnt wPC wQ wC b a c =
    coupledHyperplaneVal n yQ yC wCnt wPC wQ wC a b c := by
  unfold coupledHyperplaneVal; dsimp only; rw [sort3_comm12]; unfold phi3; ring

private lemma coupledHyperplaneVal_comm23 (n : ℕ) (yQ yC : ℤ)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ) (a b c : ℕ) :
    coupledHyperplaneVal n yQ yC wCnt wPC wQ wC a c b =
    coupledHyperplaneVal n yQ yC wCnt wPC wQ wC a b c := by
  unfold coupledHyperplaneVal; dsimp only; rw [sort3_comm23]; unfold phi3; ring

private def checkCoupledClamped (n R₁ M : ℕ) (yQ yC muX : ℤ)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ) : Bool :=
  (List.range (M / 3 + 1)).all fun x =>
    let yLo := natMax x (M - R₁ - x)
    let yHi := (M - x) / 2
    (List.range (yHi + 1 - yLo)).all fun d =>
      let y := yLo + d
      let z := M - x - y
      intBle muX (coupledHyperplaneValFast n yQ yC wCnt wPC wQ wC x y z)

private lemma coupled_ge_of_checkCoupledClamped {n R₁ M : ℕ} {yQ yC muX : ℤ}
    {wCnt wPC : ℕ × ℕ × ℕ → ℤ} {wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ}
    (hcheck : checkCoupledClamped n R₁ M yQ yC muX wCnt wPC wQ wC = true) :
    ∀ a0 a1 a2 : Fin (R₁ + 1), a0.val + a1.val + a2.val = M →
      muX ≤ coupledHyperplaneVal n yQ yC wCnt wPC wQ wC a0.val a1.val a2.val := by
  have hord : ∀ x y z : ℕ, x ≤ y → y ≤ z → z ≤ R₁ → x + y + z = M →
      muX ≤ coupledHyperplaneVal n yQ yC wCnt wPC wQ wC x y z := by
    intro x y z hxy hyz hzR hxyz
    unfold checkCoupledClamped at hcheck
    rw [List.all_eq_true] at hcheck
    have hx := hcheck x (List.mem_range.mpr (by omega))
    dsimp only at hx
    rw [natMax_eq, List.all_eq_true] at hx
    let yLo := max x (M - R₁ - x)
    have hd := hx (y - yLo) (List.mem_range.mpr (by dsimp [yLo]; omega))
    have hy_eq : yLo + (y - yLo) = y := by dsimp [yLo]; omega
    have hz_eq : M - x - y = z := by omega
    rw [hy_eq, hz_eq, intBle_eq_true_iff, coupledHyperplaneValFast_eq] at hd
    exact hd
  intro a0 a1 a2 hsum
  have ha0 : a0.val ≤ R₁ := Nat.lt_succ_iff.mp a0.isLt
  have ha1 : a1.val ≤ R₁ := Nat.lt_succ_iff.mp a1.isLt
  have ha2 : a2.val ≤ R₁ := Nat.lt_succ_iff.mp a2.isLt
  by_cases h01 : a0.val ≤ a1.val
  · by_cases h12 : a1.val ≤ a2.val
    · exact hord a0.val a1.val a2.val h01 h12 ha2 hsum
    · by_cases h02 : a0.val ≤ a2.val
      · rw [← coupledHyperplaneVal_comm23]
        exact hord a0.val a2.val a1.val h02 (by omega) ha1 (by omega)
      · rw [← coupledHyperplaneVal_comm23, ← coupledHyperplaneVal_comm12]
        exact hord a2.val a0.val a1.val (by omega) h01 ha1 (by omega)
  · by_cases h02 : a0.val ≤ a2.val
    · rw [← coupledHyperplaneVal_comm12]
      exact hord a1.val a0.val a2.val (by omega) h02 ha2 (by omega)
    · by_cases h12 : a1.val ≤ a2.val
      · rw [← coupledHyperplaneVal_comm12, ← coupledHyperplaneVal_comm23]
        exact hord a1.val a2.val a0.val h12 (by omega) ha0 (by omega)
      · rw [← coupledHyperplaneVal_comm12, ← coupledHyperplaneVal_comm23,
          ← coupledHyperplaneVal_comm12]
        exact hord a2.val a1.val a0.val (by omega) (by omega) ha0 (by omega)

private theorem codim2_flag_farkas_sym {n R₁ R₂ M : ℕ} (hM : 1 ≤ M)
    (hu₂ : UpperBound n R₂) (hu₁ : UpperBound (n + 1) R₁)
    (validLine : ℕ → ℕ → ℕ → Bool)
    (hsym : ∀ a b c : ℕ,
      validLine a b c = validLine a c b ∧ validLine a b c = validLine b a c ∧
      validLine a b c = validLine b c a ∧ validLine a b c = validLine c a b ∧
      validLine a b c = validLine c b a)
    (hsub : ∀ (s' : Finset (Point (n + 1))), IsCap s' →
      ∀ γ' : Point (n + 1), γ' ≠ 0 →
        validLine (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card = true)
    (hLineSum : ∀ c0 c1 c2 : Fin (R₂ + 1),
      validLine c0.val c1.val c2.val = true → c0.val + c1.val + c2.val ≤ R₁)
    (sortedPencils : List (ℕ × ℕ × ℕ))
    (sortedRowsBySum rowsBySum : ℕ → List (ℕ × ℕ × ℕ))
    (hSortedPencils : ∀ a0 a1 a2 : Fin (R₁ + 1),
      a0.val ≤ a1.val → a1.val ≤ a2.val → a0.val + a1.val + a2.val = M →
      (a0.val, a1.val, a2.val) ∈ sortedPencils)
    (hSortedRows : ∀ c0 c1 c2 : Fin (R₂ + 1),
      c0.val ≤ c1.val → c1.val ≤ c2.val → validLine c0.val c1.val c2.val = true →
      (c0.val, c1.val, c2.val) ∈ sortedRowsBySum (c0.val + c1.val + c2.val))
    (hRows : ∀ c0 c1 c2 : Fin (R₂ + 1),
      validLine c0.val c1.val c2.val = true →
      (c0.val, c1.val, c2.val) ∈ rowsBySum (c0.val + c1.val + c2.val))
    (yQ yC muX muZ : ℤ)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (hX_check : checkCoupledClamped n R₁ M yQ yC muX wCnt wPC wQ wC = true)
    (hZ_check : checkGridsSymClamped R₁ R₂ M validLine sortedPencils sortedRowsBySum rowsBySum muZ
      wCnt wPC wQ wC = true)
    (hstrict :
      yQ * ((3 ^ (n + 1) - 1 : ℤ) * (M : ℤ) ^ 2 + 2 * (3 ^ (n + 1) : ℤ) * (M : ℤ)) +
      yC * (2 * ((3 ^ (n + 2) : ℤ) * (M : ℤ) - (M : ℤ) ^ 3)) <
      (3 ^ (n + 2) - 1 : ℤ) * muX +
      (3 ^ (n + 2) - 1 : ℤ) * (3 ^ (n + 2) - 3 : ℤ) * muZ) :
    UpperBound (n + 2) (M - 1) :=
  codim2_flag_farkas_upperBound hM hu₂ hu₁ validLine hsym hsub yQ yC muX muZ wCnt wPC wQ wC
    (coupled_ge_of_checkCoupledClamped hX_check)
    (gridDualVal_ge_of_checkGridsSymClamped validLine hsym hLineSum sortedPencils sortedRowsBySum
      rowsBySum hSortedPencils hSortedRows hRows muZ wCnt wPC wQ wC hZ_check)
    hstrict

private def mask5 : ℕ → Bool :=
  fun k => (if Nat.ble (k + 1) 111 then (if Nat.ble (k + 1) 42 then (if Nat.ble (k + 1) 14 then
    (if Nat.ble (k + 1) 7 then (if Nat.ble (k + 1) 5 then (Nat.beq k 4) else (Nat.beq k 5)) else
    (if Nat.ble (k + 1) 8 then (Nat.beq k 7) else (if Nat.ble (k + 1) 13 then (Nat.beq k 8) else
    (Nat.beq k 13)))) else (if Nat.ble (k + 1) 28 then (if Nat.ble (k + 1) 16 then (Nat.beq k 14)
    else (if Nat.ble (k + 1) 17 then (Nat.beq k 16) else (Nat.beq k 17))) else (if Nat.ble (k + 1)
    29 then (Nat.beq k 28) else (if Nat.ble (k + 1) 39 then (Nat.beq k 29) else (Nat.beq k 39)))))
    else (if Nat.ble (k + 1) 69 then (if Nat.ble (k + 1) 55 then (if Nat.ble (k + 1) 45 then
    (Nat.beq k 42) else (Nat.beq k 45)) else (if Nat.ble (k + 1) 56 then (Nat.beq k 55) else (if
    Nat.ble (k + 1) 66 then (Nat.beq k 56) else (Nat.beq k 66)))) else (if Nat.ble (k + 1) 99 then
    (if Nat.ble (k + 1) 72 then (Nat.beq k 69) else (if Nat.ble (k + 1) 90 then (Nat.beq k 72)
    else (Nat.beq k 90))) else (if Nat.ble (k + 1) 109 then (Nat.beq k 99) else (if Nat.ble (k +
    1) 110 then (Nat.beq k 109) else (Nat.beq k 110)))))) else (if Nat.ble (k + 1) 152 then (if
    Nat.ble (k + 1) 133 then (if Nat.ble (k + 1) 122 then (if Nat.ble (k + 1) 114 then (Nat.beq k
    111) else (Nat.beq k 114)) else (if Nat.ble (k + 1) 124 then (Nat.beq k 122) else (if Nat.ble
    (k + 1) 131 then (Nat.beq k 124) else (Nat.beq k 131)))) else (if Nat.ble (k + 1) 138 then (if
    Nat.ble (k + 1) 136 then (Nat.beq k 133) else (if Nat.ble (k + 1) 137 then (Nat.beq k 136)
    else (Nat.beq k 137))) else (if Nat.ble (k + 1) 141 then (Nat.beq k 138) else (if Nat.ble (k +
    1) 148 then (Nat.beq k 141) else (Nat.beq k 148))))) else (if Nat.ble (k + 1) 181 then (if
    Nat.ble (k + 1) 165 then (if Nat.ble (k + 1) 157 then (Nat.beq k 152) else (if Nat.ble (k + 1)
    161 then (Nat.beq k 157) else (Nat.beq k 161))) else (if Nat.ble (k + 1) 168 then (Nat.beq k
    165) else (if Nat.ble (k + 1) 171 then (Nat.beq k 168) else (Nat.beq k 171)))) else (if
    Nat.ble (k + 1) 205 then (if Nat.ble (k + 1) 182 then (Nat.beq k 181) else (if Nat.ble (k + 1)
    203 then (Nat.beq k 182) else (Nat.beq k 203))) else (if Nat.ble (k + 1) 229 then (Nat.beq k
    205) else (if Nat.ble (k + 1) 233 then (Nat.beq k 229) else (Nat.beq k 233)))))))

private def pts5 : List ℕ := [4, 5, 7, 8, 13, 14, 16, 17, 28, 29, 39, 42, 45, 55, 56, 66, 69, 72,
  90, 99, 109, 110, 111, 114, 122, 124, 131, 133, 136, 137, 138, 141, 148, 152, 157, 161, 165, 168,
  171, 181, 182, 203, 205, 229, 233]

private theorem lowerBound_5 : LowerBound 5 45 := lowerBound_of_pts 5 45 mask5 pts5 rfl rfl rfl rfl

private theorem upperBound_0 : UpperBound 0 1 := by
  intro s _
  calc s.card ≤ (univ : Finset (Point 0)).card := card_le_univ s
    _ = 1 := by simp

private theorem upperBound_1 : UpperBound 1 2 :=
  hyperplane_farkas_upperBound (n := 0) (R := 1) (M := 3) (by decide) upperBound_0 (-1) 1 (-3) (by
    decide) (by decide)

private theorem upperBound_2 : UpperBound 2 4 :=
  hyperplane_farkas_upperBound (n := 1) (R := 2) (M := 5) (by decide) upperBound_1 (-1) 1 (-11) (by
    decide) (by decide)

private theorem upperBound_3 : UpperBound 3 9 := by
  intro s hs
  rw [← MathlibExt.Combinatorics.Additive.ThreeAPFreeValuesWanted.capSet_dim_three]
  exact ((isCap_iff_threeAPFree s).mp hs).le_addRothNumber (Finset.subset_univ _)

-- Three- and four-dimensional pencil constraints.

private def validLine3Triv (a b c : ℕ) : Bool :=
  Nat.ble a 4 && Nat.ble b 4 && Nat.ble c 4 && Nat.ble (a + b + c) 9

private lemma validLine3Triv_sym (a b c : ℕ) :
    validLine3Triv a b c = validLine3Triv a c b ∧
    validLine3Triv a b c = validLine3Triv b a c ∧
    validLine3Triv a b c = validLine3Triv b c a ∧
    validLine3Triv a b c = validLine3Triv c a b ∧
    validLine3Triv a b c = validLine3Triv c b a := by
  unfold validLine3Triv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Nat.ble_eq]; omega)

private lemma validLine3Triv_holds (s' : Finset (Point 3)) (hs' : IsCap s')
    (γ' : Point 3) (hγ' : γ' ≠ 0) :
    validLine3Triv (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card = true := by
  unfold validLine3Triv
  simp only [Bool.and_eq_true, Nat.ble_eq]
  refine ⟨⟨⟨fiber_upperBound upperBound_2 hs' hγ' 0,
    fiber_upperBound upperBound_2 hs' hγ' 1⟩,
    fiber_upperBound upperBound_2 hs' hγ' 2⟩, ?_⟩
  rw [fiber_card_sum]
  exact upperBound_3 s' hs'

private theorem upperBound_4 : UpperBound 4 20 := by
  intro s hs
  rw [← MathlibExt.Combinatorics.Additive.ThreeAPFreeValuesWanted.capSet_dim_four]
  exact ((isCap_iff_threeAPFree s).mp hs).le_addRothNumber (Finset.subset_univ _)

private def validLine3Clean (a b c : ℕ) : Bool :=
  validLine3Triv a b c && !(let t := sort3Fast a b c; Nat.beq t.1 2 && Nat.beq t.2.1 3 && Nat.beq
    t.2.2 4)

private lemma sort3_sum (a b c : ℕ) : (sort3 a b c).1 + (sort3 a b c).2.1 + (sort3 a b c).2.2 = a +
  b + c := by
  unfold sort3
  split_ifs <;> dsimp only <;> omega

private lemma validLine3Clean_sym (a b c : ℕ) :
    validLine3Clean a b c = validLine3Clean a c b ∧
    validLine3Clean a b c = validLine3Clean b a c ∧
    validLine3Clean a b c = validLine3Clean b c a ∧
    validLine3Clean a b c = validLine3Clean c a b ∧
    validLine3Clean a b c = validLine3Clean c b a := by
  have hs := validLine3Triv_sym a b c
  have s12 : sort3Fast b a c = sort3Fast a b c := by rw [sort3Fast_eq, sort3Fast_eq, sort3_comm12]
  have s23 : sort3Fast a c b = sort3Fast a b c := by rw [sort3Fast_eq, sort3Fast_eq, sort3_comm23]
  have s13 : sort3Fast c b a = sort3Fast a b c := by rw [sort3Fast_eq, sort3Fast_eq, sort3_comm13]
  have sbca : sort3Fast b c a = sort3Fast a b c := by rw [sort3Fast_eq, sort3Fast_eq, sort3_comm23,
    sort3_comm12]
  have scab : sort3Fast c a b = sort3Fast a b c := by rw [sort3Fast_eq, sort3Fast_eq, sort3_comm12,
    sort3_comm23]
  unfold validLine3Clean
  dsimp only
  exact ⟨by rw [hs.1, s23], by rw [hs.2.1, s12], by rw [hs.2.2.1, sbca],
         by rw [hs.2.2.2.1, scab], by rw [hs.2.2.2.2, s13]⟩

private lemma validLine3Clean_holds (s' : Finset (Point 3)) (hs' : IsCap s')
    (γ' : Point 3) (hγ' : γ' ≠ 0) :
    validLine3Clean (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card = true := by
  have htriv := validLine3Triv_holds s' hs' γ' hγ'
  unfold validLine3Clean
  rw [htriv, Bool.true_and]
  by_contra hbad
  have hbad_eq : sort3 (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card = (2, 3, 4)
    := by
    dsimp only at hbad
    rw [sort3Fast_eq] at hbad
    have hb2 : (Nat.beq (sort3 (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card).1 2
      &&
        Nat.beq (sort3 (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card).2.1 3 &&
        Nat.beq (sort3 (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card).2.2 4) =
          true := by
      revert hbad
      cases (Nat.beq (sort3 (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card).1 2 &&
        Nat.beq (sort3 (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card).2.1 3 &&
        Nat.beq (sort3 (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card).2.2 4) <;>
          simp
    simp only [Bool.and_eq_true, Nat.beq_eq] at hb2
    exact Prod.ext hb2.1.1 (Prod.ext hb2.1.2 hb2.2)
  have hcard9 : s'.card = 9 := by
    have hsum := fiber_card_sum s' γ'
    have hss := sort3_sum (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card
    rw [hbad_eq] at hss
    dsimp only at hss
    omega
  let D := univ.erase (0 : Point 3)
  let W (α : Point 3) : ℤ :=
    9 * (fiberZ s' α 0 ^ 2 + fiberZ s' α 1 ^ 2 + fiberZ s' α 2 ^ 2) +
    phi3 (fiberZ s' α 0) (fiberZ s' α 1) (fiberZ s' α 2)
  have hge : ∀ α ∈ D, (243 : ℤ) ≤ W α := by
    intro α hα
    have hα0 := (mem_erase.mp hα).1
    let f0 : Fin 5 := ⟨(fiber s' α 0).card, Nat.lt_succ_of_le (fiber_upperBound upperBound_2 hs'
      hα0 0)⟩
    let f1 : Fin 5 := ⟨(fiber s' α 1).card, Nat.lt_succ_of_le (fiber_upperBound upperBound_2 hs'
      hα0 1)⟩
    let f2 : Fin 5 := ⟨(fiber s' α 2).card, Nat.lt_succ_of_le (fiber_upperBound upperBound_2 hs'
      hα0 2)⟩
    have hf : f0.val + f1.val + f2.val = 9 := (fiber_card_sum s' α).trans hcard9
    exact (by decide : ∀ a0 a1 a2 : Fin 5, a0.val + a1.val + a2.val = 9 →
      (243 : ℤ) ≤ 9 * ((a0.val : ℤ)^2 + (a1.val : ℤ)^2 + (a2.val : ℤ)^2) +
        phi3 (a0.val : ℤ) (a1.val : ℤ) (a2.val : ℤ)) f0 f1 f2 hf
  have hstrict_γ : (261 : ℤ) ≤ W γ' := by
    let f0 : Fin 5 := ⟨(fiber s' γ' 0).card, Nat.lt_succ_of_le (fiber_upperBound upperBound_2 hs'
      hγ' 0)⟩
    let f1 : Fin 5 := ⟨(fiber s' γ' 1).card, Nat.lt_succ_of_le (fiber_upperBound upperBound_2 hs'
      hγ' 1)⟩
    let f2 : Fin 5 := ⟨(fiber s' γ' 2).card, Nat.lt_succ_of_le (fiber_upperBound upperBound_2 hs'
      hγ' 2)⟩
    exact (by decide : ∀ a0 a1 a2 : Fin 5, sort3 a0.val a1.val a2.val = (2, 3, 4) →
      (261 : ℤ) ≤ 9 * ((a0.val : ℤ)^2 + (a1.val : ℤ)^2 + (a2.val : ℤ)^2) +
        phi3 (a0.val : ℤ) (a1.val : ℤ) (a2.val : ℤ)) f0 f1 f2 hbad_eq
  have hmem : γ' ∈ D := mem_erase.mpr ⟨hγ', mem_univ _⟩
  have hsplit := add_sum_erase D W hmem
  have herase_card : ((D.erase γ').card : ℤ) = 25 := by
    have hc : (D.erase γ').card = 25 := by
      rw [card_erase_of_mem hmem]
      decide
    exact_mod_cast hc
  have hrest : 25 * 243 ≤ ∑ α ∈ D.erase γ', W α := by
    rw [← herase_card, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun α hα => hge α (mem_erase.mp hα).2
  have htot : ∑ α ∈ D, W α = 6318 := by
    dsimp [W, D]
    rw [sum_add_distrib, ← mul_sum, hyperplane_quadratic_sum s', hyperplane_cubic_sum hs', hcard9]
    norm_num
  omega

private def vl3Clean_sortedRows (s : ℕ) : List (ℕ × ℕ × ℕ) :=
  (if Nat.ble (s + 1) 5 then (if Nat.ble (s + 1) 2 then (if Nat.ble (s + 1) 1 then (if Nat.beq s 0
    then [(0, 0, 0)] else []) else (if Nat.beq s 1 then [(0, 0, 1)] else [])) else (if Nat.ble (s
    + 1) 3 then (if Nat.beq s 2 then [(0, 0, 2), (0, 1, 1)] else []) else (if Nat.ble (s + 1) 4
    then (if Nat.beq s 3 then [(0, 0, 3), (0, 1, 2), (1, 1, 1)] else []) else (if Nat.beq s 4 then
    [(0, 0, 4), (0, 1, 3), (0, 2, 2), (1, 1, 2)] else [])))) else (if Nat.ble (s + 1) 7 then (if
    Nat.ble (s + 1) 6 then (if Nat.beq s 5 then [(0, 1, 4), (0, 2, 3), (1, 1, 3), (1, 2, 2)] else
    []) else (if Nat.beq s 6 then [(0, 2, 4), (0, 3, 3), (1, 1, 4), (1, 2, 3), (2, 2, 2)] else
    [])) else (if Nat.ble (s + 1) 8 then (if Nat.beq s 7 then [(0, 3, 4), (1, 2, 4), (1, 3, 3),
    (2, 2, 3)] else []) else (if Nat.ble (s + 1) 9 then (if Nat.beq s 8 then [(0, 4, 4), (1, 3,
    4), (2, 2, 4), (2, 3, 3)] else []) else (if Nat.beq s 9 then [(1, 4, 4), (3, 3, 3)] else
    [])))))

private def vl3Clean_rows (s : ℕ) : List (ℕ × ℕ × ℕ) :=
  (if Nat.ble (s + 1) 5 then (if Nat.ble (s + 1) 2 then (if Nat.ble (s + 1) 1 then (if Nat.beq s 0
    then [(0, 0, 0)] else []) else (if Nat.beq s 1 then [(0, 0, 1), (0, 1, 0), (1, 0, 0)] else
    [])) else (if Nat.ble (s + 1) 3 then (if Nat.beq s 2 then [(0, 0, 2), (0, 2, 0), (2, 0, 0),
    (0, 1, 1), (1, 0, 1), (1, 1, 0)] else []) else (if Nat.ble (s + 1) 4 then (if Nat.beq s 3 then
    [(0, 0, 3), (0, 3, 0), (3, 0, 0), (0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2,
    1, 0), (1, 1, 1)] else []) else (if Nat.beq s 4 then [(0, 0, 4), (0, 4, 0), (4, 0, 0), (0, 1,
    3), (0, 3, 1), (1, 0, 3), (1, 3, 0), (3, 0, 1), (3, 1, 0), (0, 2, 2), (2, 0, 2), (2, 2, 0),
    (1, 1, 2), (1, 2, 1), (2, 1, 1)] else [])))) else (if Nat.ble (s + 1) 7 then (if Nat.ble (s +
    1) 6 then (if Nat.beq s 5 then [(0, 1, 4), (0, 4, 1), (1, 0, 4), (1, 4, 0), (4, 0, 1), (4, 1,
    0), (0, 2, 3), (0, 3, 2), (2, 0, 3), (2, 3, 0), (3, 0, 2), (3, 2, 0), (1, 1, 3), (1, 3, 1),
    (3, 1, 1), (1, 2, 2), (2, 1, 2), (2, 2, 1)] else []) else (if Nat.beq s 6 then [(0, 2, 4), (0,
    4, 2), (2, 0, 4), (2, 4, 0), (4, 0, 2), (4, 2, 0), (0, 3, 3), (3, 0, 3), (3, 3, 0), (1, 1, 4),
    (1, 4, 1), (4, 1, 1), (1, 2, 3), (1, 3, 2), (2, 1, 3), (2, 3, 1), (3, 1, 2), (3, 2, 1), (2, 2,
    2)] else [])) else (if Nat.ble (s + 1) 8 then (if Nat.beq s 7 then [(0, 3, 4), (0, 4, 3), (3,
    0, 4), (3, 4, 0), (4, 0, 3), (4, 3, 0), (1, 2, 4), (1, 4, 2), (2, 1, 4), (2, 4, 1), (4, 1, 2),
    (4, 2, 1), (1, 3, 3), (3, 1, 3), (3, 3, 1), (2, 2, 3), (2, 3, 2), (3, 2, 2)] else []) else (if
    Nat.ble (s + 1) 9 then (if Nat.beq s 8 then [(0, 4, 4), (4, 0, 4), (4, 4, 0), (1, 3, 4), (1,
    4, 3), (3, 1, 4), (3, 4, 1), (4, 1, 3), (4, 3, 1), (2, 2, 4), (2, 4, 2), (4, 2, 2), (2, 3, 3),
    (3, 2, 3), (3, 3, 2)] else []) else (if Nat.beq s 9 then [(1, 4, 4), (4, 1, 4), (4, 4, 1), (3,
    3, 3)] else [])))))

private def cert4_f19_wCnt (t : ℕ × ℕ × ℕ) : ℤ :=
  if Nat.beq (t.1 + t.2.1 + t.2.2) 19 then (let k := t.1 * 10 + t.2.1; (if Nat.ble (k + 1) 47 then
    (if Nat.ble (k + 1) 37 then (if Nat.ble (k + 1) 28 then (if Nat.beq k 19 then (Int.ofNat
    10000) else (Int.ofNat 0)) else (if Nat.beq k 28 then (Int.negSucc 9999) else (Int.ofNat 0)))
    else (if Nat.ble (k + 1) 38 then (if Nat.beq k 37 then (Int.negSucc 9999) else (Int.ofNat 0))
    else (if Nat.ble (k + 1) 46 then (if Nat.beq k 38 then (Int.ofNat 10000) else (Int.ofNat 0))
    else (if Nat.beq k 46 then (Int.ofNat 10000) else (Int.ofNat 0))))) else (if Nat.ble (k + 1)
    56 then (if Nat.ble (k + 1) 55 then (if Nat.beq k 47 then (Int.negSucc 9999) else (Int.ofNat
    0)) else (if Nat.beq k 55 then (Int.negSucc 9999) else (Int.ofNat 0))) else (if Nat.ble (k +
    1) 57 then (if Nat.beq k 56 then (Int.ofNat 10000) else (Int.ofNat 0)) else (if Nat.ble (k +
    1) 66 then (if Nat.beq k 57 then (Int.negSucc 9999) else (Int.ofNat 0)) else (if Nat.beq k 66
    then (Int.ofNat 10000) else (Int.ofNat 0))))))) else (Int.ofNat 0)

private def cert4_f19_wPC (t : ℕ × ℕ × ℕ) : ℤ :=
  if Nat.beq (t.1 + t.2.1 + t.2.2) 19 then (let k := t.1 * 10 + t.2.1; (if Nat.ble (k + 1) 47 then
    (if Nat.ble (k + 1) 37 then (if Nat.ble (k + 1) 28 then (if Nat.beq k 19 then (Int.ofNat
    10000) else (Int.ofNat 0)) else (if Nat.beq k 28 then (Int.ofNat 10000) else (Int.ofNat 0)))
    else (if Nat.ble (k + 1) 38 then (if Nat.beq k 37 then (Int.ofNat 10000) else (Int.ofNat 0))
    else (if Nat.ble (k + 1) 46 then (if Nat.beq k 38 then (Int.negSucc 3758) else (Int.ofNat 0))
    else (if Nat.beq k 46 then (Int.negSucc 931) else (Int.ofNat 0))))) else (if Nat.ble (k + 1)
    56 then (if Nat.ble (k + 1) 55 then (if Nat.beq k 47 then (Int.ofNat 871) else (Int.ofNat 0))
    else (if Nat.beq k 55 then (Int.ofNat 10000) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 57
    then (if Nat.beq k 56 then (Int.ofNat 1546) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 66
    then (if Nat.beq k 57 then (Int.ofNat 773) else (Int.ofNat 0)) else (if Nat.beq k 66 then
    (Int.ofNat 1493) else (Int.ofNat 0))))))) else (Int.ofNat 0)

private def cert4_f19_wQ (t : ℕ × ℕ × ℕ) (r : ℕ) : ℤ :=
  if Nat.beq (t.1 + t.2.1 + t.2.2) 19 && Nat.ble r 9 then (let k := (t.1 * 10 + t.2.1) * 10 + r;
    (if Nat.ble (k + 1) 469 then (if Nat.ble (k + 1) 377 then (if Nat.ble (k + 1) 288 then (if
    Nat.ble (k + 1) 199 then (if Nat.beq k 191 then (Int.ofNat 10000) else (Int.ofNat 0)) else (if
    Nat.ble (k + 1) 282 then (if Nat.beq k 199 then (Int.ofNat 1069) else (Int.ofNat 0)) else (if
    Nat.beq k 282 then (Int.negSucc 9999) else (Int.ofNat 0)))) else (if Nat.ble (k + 1) 289 then
    (if Nat.beq k 288 then (Int.ofNat 4194) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 373 then
    (if Nat.beq k 289 then (Int.negSucc 9999) else (Int.ofNat 0)) else (if Nat.beq k 373 then
    (Int.negSucc 9999) else (Int.ofNat 0))))) else (if Nat.ble (k + 1) 388 then (if Nat.ble (k +
    1) 379 then (if Nat.beq k 377 then (Int.ofNat 8911) else (Int.ofNat 0)) else (if Nat.ble (k +
    1) 383 then (if Nat.beq k 379 then (Int.negSucc 9999) else (Int.ofNat 0)) else (if Nat.beq k
    383 then (Int.negSucc 4545) else (Int.ofNat 0)))) else (if Nat.ble (k + 1) 464 then (if
    Nat.beq k 388 then (Int.ofNat 10000) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 466 then (if
    Nat.beq k 464 then (Int.negSucc 9999) else (Int.ofNat 0)) else (if Nat.beq k 466 then
    (Int.ofNat 10000) else (Int.ofNat 0)))))) else (if Nat.ble (k + 1) 565 then (if Nat.ble (k +
    1) 478 then (if Nat.ble (k + 1) 474 then (if Nat.beq k 469 then (Int.ofNat 10000) else
    (Int.ofNat 0)) else (if Nat.ble (k + 1) 477 then (if Nat.beq k 474 then (Int.ofNat 10000) else
    (Int.ofNat 0)) else (if Nat.beq k 477 then (Int.ofNat 3375) else (Int.ofNat 0)))) else (if
    Nat.ble (k + 1) 555 then (if Nat.beq k 478 then (Int.ofNat 646) else (Int.ofNat 0)) else (if
    Nat.ble (k + 1) 559 then (if Nat.beq k 555 then (Int.ofNat 6887) else (Int.ofNat 0)) else (if
    Nat.beq k 559 then (Int.negSucc 9999) else (Int.ofNat 0))))) else (if Nat.ble (k + 1) 575 then
    (if Nat.ble (k + 1) 566 then (if Nat.beq k 565 then (Int.ofNat 10000) else (Int.ofNat 0)) else
    (if Nat.ble (k + 1) 568 then (if Nat.beq k 566 then (Int.ofNat 7100) else (Int.ofNat 0)) else
    (if Nat.beq k 568 then (Int.negSucc 5779) else (Int.ofNat 0)))) else (if Nat.ble (k + 1) 666
    then (if Nat.ble (k + 1) 577 then (if Nat.beq k 575 then (Int.negSucc 9999) else (Int.ofNat
    0)) else (if Nat.beq k 577 then (Int.ofNat 6755) else (Int.ofNat 0))) else (if Nat.ble (k + 1)
    667 then (if Nat.beq k 666 then (Int.ofNat 5193) else (Int.ofNat 0)) else (if Nat.beq k 667
    then (Int.negSucc 4877) else (Int.ofNat 0)))))))) else (Int.ofNat 0)

private def cert4_f19_wC (t : ℕ × ℕ × ℕ) (r : ℕ) : ℤ :=
  if Nat.beq (t.1 + t.2.1 + t.2.2) 19 && Nat.ble r 9 then (let k := (t.1 * 10 + t.2.1) * 10 + r;
    (if Nat.ble (k + 1) 469 then (if Nat.ble (k + 1) 377 then (if Nat.ble (k + 1) 288 then (if
    Nat.ble (k + 1) 199 then (if Nat.beq k 191 then (Int.ofNat 10000) else (Int.ofNat 0)) else (if
    Nat.ble (k + 1) 282 then (if Nat.beq k 199 then (Int.ofNat 1980) else (Int.ofNat 0)) else (if
    Nat.beq k 282 then (Int.ofNat 671) else (Int.ofNat 0)))) else (if Nat.ble (k + 1) 289 then (if
    Nat.beq k 288 then (Int.ofNat 1325) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 373 then (if
    Nat.beq k 289 then (Int.negSucc 474) else (Int.ofNat 0)) else (if Nat.beq k 373 then
    (Int.negSucc 5894) else (Int.ofNat 0))))) else (if Nat.ble (k + 1) 388 then (if Nat.ble (k +
    1) 379 then (if Nat.beq k 377 then (Int.ofNat 7207) else (Int.ofNat 0)) else (if Nat.ble (k +
    1) 383 then (if Nat.beq k 379 then (Int.ofNat 2788) else (Int.ofNat 0)) else (if Nat.beq k 383
    then (Int.negSucc 4664) else (Int.ofNat 0)))) else (if Nat.ble (k + 1) 464 then (if Nat.beq k
    388 then (Int.ofNat 1610) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 466 then (if Nat.beq k
    464 then (Int.negSucc 4672) else (Int.ofNat 0)) else (if Nat.beq k 466 then (Int.negSucc 1631)
    else (Int.ofNat 0)))))) else (if Nat.ble (k + 1) 565 then (if Nat.ble (k + 1) 478 then (if
    Nat.ble (k + 1) 474 then (if Nat.beq k 469 then (Int.ofNat 4229) else (Int.ofNat 0)) else (if
    Nat.ble (k + 1) 477 then (if Nat.beq k 474 then (Int.ofNat 1788) else (Int.ofNat 0)) else (if
    Nat.beq k 477 then (Int.negSucc 867) else (Int.ofNat 0)))) else (if Nat.ble (k + 1) 555 then
    (if Nat.beq k 478 then (Int.ofNat 2418) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 559 then
    (if Nat.beq k 555 then (Int.ofNat 8118) else (Int.ofNat 0)) else (if Nat.beq k 559 then
    (Int.ofNat 9934) else (Int.ofNat 0))))) else (if Nat.ble (k + 1) 575 then (if Nat.ble (k + 1)
    566 then (if Nat.beq k 565 then (Int.ofNat 1710) else (Int.ofNat 0)) else (if Nat.ble (k + 1)
    568 then (if Nat.beq k 566 then (Int.ofNat 1265) else (Int.ofNat 0)) else (if Nat.beq k 568
    then (Int.ofNat 920) else (Int.ofNat 0)))) else (if Nat.ble (k + 1) 666 then (if Nat.ble (k +
    1) 577 then (if Nat.beq k 575 then (Int.negSucc 2416) else (Int.ofNat 0)) else (if Nat.beq k
    577 then (Int.ofNat 1445) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 667 then (if Nat.beq k
    666 then (Int.ofNat 816) else (Int.ofNat 0)) else (if Nat.beq k 667 then (Int.ofNat 542) else
    (Int.ofNat 0)))))))) else (Int.ofNat 0)

private def cert4_f19_sortedPencils : List (ℕ × ℕ × ℕ) :=
  [(1, 9, 9), (2, 8, 9), (3, 7, 9), (3, 8, 8), (4, 6, 9), (4, 7, 8), (5, 5, 9), (5, 6, 8), (5, 7,
    7), (6, 6, 7)]

private def cert4_f20_wCnt (t : ℕ × ℕ × ℕ) : ℤ :=
  if Nat.beq (t.1 + t.2.1 + t.2.2) 20 then (let k := t.1 * 10 + t.2.1; (if Nat.ble (k + 1) 56 then
    (if Nat.ble (k + 1) 47 then (if Nat.ble (k + 1) 38 then (if Nat.beq k 29 then (Int.ofNat 1000)
    else (Int.ofNat 0)) else (if Nat.beq k 38 then (Int.ofNat 1000) else (Int.ofNat 0))) else (if
    Nat.ble (k + 1) 48 then (if Nat.beq k 47 then (Int.negSucc 999) else (Int.ofNat 0)) else (if
    Nat.beq k 48 then (Int.ofNat 1000) else (Int.ofNat 0)))) else (if Nat.ble (k + 1) 66 then (if
    Nat.ble (k + 1) 57 then (if Nat.beq k 56 then (Int.ofNat 1000) else (Int.ofNat 0)) else (if
    Nat.beq k 57 then (Int.negSucc 999) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 67 then (if
    Nat.beq k 66 then (Int.negSucc 999) else (Int.ofNat 0)) else (if Nat.beq k 67 then (Int.ofNat
    1000) else (Int.ofNat 0)))))) else (Int.ofNat 0)

private def cert4_f20_wPC (t : ℕ × ℕ × ℕ) : ℤ :=
  if Nat.beq (t.1 + t.2.1 + t.2.2) 20 then (let k := t.1 * 10 + t.2.1; (if Nat.ble (k + 1) 56 then
    (if Nat.ble (k + 1) 47 then (if Nat.ble (k + 1) 38 then (if Nat.beq k 29 then (Int.ofNat 1000)
    else (Int.ofNat 0)) else (if Nat.beq k 38 then (Int.ofNat 1000) else (Int.ofNat 0))) else (if
    Nat.ble (k + 1) 48 then (if Nat.beq k 47 then (Int.ofNat 871) else (Int.ofNat 0)) else (if
    Nat.beq k 48 then (Int.negSucc 55) else (Int.ofNat 0)))) else (if Nat.ble (k + 1) 66 then (if
    Nat.ble (k + 1) 57 then (if Nat.beq k 56 then (Int.ofNat 868) else (Int.ofNat 0)) else (if
    Nat.beq k 57 then (Int.ofNat 599) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 67 then (if
    Nat.beq k 66 then (Int.ofNat 450) else (Int.ofNat 0)) else (if Nat.beq k 67 then (Int.ofNat
    828) else (Int.ofNat 0)))))) else (Int.ofNat 0)

private def cert4_f20_wQ (t : ℕ × ℕ × ℕ) (r : ℕ) : ℤ :=
  if Nat.beq (t.1 + t.2.1 + t.2.2) 20 && Nat.ble r 9 then (let k := (t.1 * 10 + t.2.1) * 10 + r;
    (if Nat.ble (k + 1) 565 then (if Nat.ble (k + 1) 474 then (if Nat.ble (k + 1) 383 then (if
    Nat.ble (k + 1) 299 then (if Nat.beq k 292 then (Int.negSucc 999) else (Int.ofNat 0)) else (if
    Nat.beq k 299 then (Int.ofNat 1000) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 388 then (if
    Nat.beq k 383 then (Int.negSucc 999) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 389 then (if
    Nat.beq k 388 then (Int.ofNat 1000) else (Int.ofNat 0)) else (if Nat.beq k 389 then
    (Int.negSucc 27) else (Int.ofNat 0))))) else (if Nat.ble (k + 1) 479 then (if Nat.ble (k + 1)
    477 then (if Nat.beq k 474 then (Int.negSucc 999) else (Int.ofNat 0)) else (if Nat.beq k 477
    then (Int.negSucc 999) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 484 then (if Nat.beq k
    479 then (Int.negSucc 999) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 488 then (if Nat.beq k
    484 then (Int.ofNat 1000) else (Int.ofNat 0)) else (if Nat.beq k 488 then (Int.ofNat 1000)
    else (Int.ofNat 0)))))) else (if Nat.ble (k + 1) 578 then (if Nat.ble (k + 1) 569 then (if
    Nat.ble (k + 1) 566 then (if Nat.beq k 565 then (Int.ofNat 1000) else (Int.ofNat 0)) else (if
    Nat.beq k 566 then (Int.ofNat 1000) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 575 then (if
    Nat.beq k 569 then (Int.negSucc 999) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 577 then (if
    Nat.beq k 575 then (Int.ofNat 1000) else (Int.ofNat 0)) else (if Nat.beq k 577 then (Int.ofNat
    1000) else (Int.ofNat 0))))) else (if Nat.ble (k + 1) 668 then (if Nat.ble (k + 1) 666 then
    (if Nat.beq k 578 then (Int.negSucc 999) else (Int.ofNat 0)) else (if Nat.beq k 666 then
    (Int.ofNat 1000) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 676 then (if Nat.beq k 668 then
    (Int.negSucc 999) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 677 then (if Nat.beq k 676 then
    (Int.ofNat 1000) else (Int.ofNat 0)) else (if Nat.beq k 677 then (Int.negSucc 918) else
    (Int.ofNat 0)))))))) else (Int.ofNat 0)

private def cert4_f20_wC (t : ℕ × ℕ × ℕ) (r : ℕ) : ℤ :=
  if Nat.beq (t.1 + t.2.1 + t.2.2) 20 && Nat.ble r 9 then (let k := (t.1 * 10 + t.2.1) * 10 + r;
    (if Nat.ble (k + 1) 565 then (if Nat.ble (k + 1) 474 then (if Nat.ble (k + 1) 383 then (if
    Nat.ble (k + 1) 299 then (if Nat.beq k 292 then (Int.negSucc 999) else (Int.ofNat 0)) else (if
    Nat.beq k 299 then (Int.ofNat 893) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 388 then (if
    Nat.beq k 383 then (Int.negSucc 777) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 389 then (if
    Nat.beq k 388 then (Int.ofNat 747) else (Int.ofNat 0)) else (if Nat.beq k 389 then (Int.ofNat
    1000) else (Int.ofNat 0))))) else (if Nat.ble (k + 1) 479 then (if Nat.ble (k + 1) 477 then
    (if Nat.beq k 474 then (Int.ofNat 209) else (Int.ofNat 0)) else (if Nat.beq k 477 then
    (Int.negSucc 486) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 484 then (if Nat.beq k 479
    then (Int.negSucc 424) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 488 then (if Nat.beq k 484
    then (Int.ofNat 1000) else (Int.ofNat 0)) else (if Nat.beq k 488 then (Int.ofNat 620) else
    (Int.ofNat 0)))))) else (if Nat.ble (k + 1) 578 then (if Nat.ble (k + 1) 569 then (if Nat.ble
    (k + 1) 566 then (if Nat.beq k 565 then (Int.ofNat 1000) else (Int.ofNat 0)) else (if Nat.beq
    k 566 then (Int.ofNat 284) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 575 then (if Nat.beq
    k 569 then (Int.ofNat 1000) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 577 then (if Nat.beq
    k 575 then (Int.ofNat 510) else (Int.ofNat 0)) else (if Nat.beq k 577 then (Int.ofNat 329)
    else (Int.ofNat 0))))) else (if Nat.ble (k + 1) 668 then (if Nat.ble (k + 1) 666 then (if
    Nat.beq k 578 then (Int.ofNat 1000) else (Int.ofNat 0)) else (if Nat.beq k 666 then (Int.ofNat
    253) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 676 then (if Nat.beq k 668 then
    (Int.negSucc 18) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 677 then (if Nat.beq k 676 then
    (Int.ofNat 132) else (Int.ofNat 0)) else (if Nat.beq k 677 then (Int.ofNat 1000) else
    (Int.ofNat 0)))))))) else (Int.ofNat 0)

private def cert4_f20_sortedPencils : List (ℕ × ℕ × ℕ) :=
  [(2, 9, 9), (3, 8, 9), (4, 7, 9), (4, 8, 8), (5, 6, 9), (5, 7, 8), (6, 6, 8), (6, 7, 7)]

private def forb4_19 (a b c : ℕ) : Bool :=
  let t := sort3Fast a b c; (Nat.beq t.1 3 && Nat.beq t.2.1 7 && Nat.beq t.2.2 9) || (Nat.beq t.1
    3 && Nat.beq t.2.1 8 && Nat.beq t.2.2 8) || (Nat.beq t.1 4 && Nat.beq t.2.1 6 && Nat.beq t.2.2
    9) || (Nat.beq t.1 4 && Nat.beq t.2.1 7 && Nat.beq t.2.2 8) || (Nat.beq t.1 5 && Nat.beq t.2.1
    5 && Nat.beq t.2.2 9) || (Nat.beq t.1 5 && Nat.beq t.2.1 7 && Nat.beq t.2.2 7)

private def forb4_20 (a b c : ℕ) : Bool :=
  let t := sort3Fast a b c; (Nat.beq t.1 3 && Nat.beq t.2.1 8 && Nat.beq t.2.2 9) || (Nat.beq t.1
    4 && Nat.beq t.2.1 7 && Nat.beq t.2.2 9) || (Nat.beq t.1 4 && Nat.beq t.2.1 8 && Nat.beq t.2.2
    8) || (Nat.beq t.1 5 && Nat.beq t.2.1 6 && Nat.beq t.2.2 9) || (Nat.beq t.1 5 && Nat.beq t.2.1
    7 && Nat.beq t.2.2 8) || (Nat.beq t.1 6 && Nat.beq t.2.1 7 && Nat.beq t.2.2 7)

private lemma forb4_19_swap (a b c : ℕ) : forb4_19 a b c = forb4_19 a c b := by
  unfold forb4_19; dsimp only; rw [sort3Fast_eq, sort3Fast_eq, sort3_comm23]

private lemma forb4_20_swap (a b c : ℕ) : forb4_20 a b c = forb4_20 a c b := by
  unfold forb4_20; dsimp only; rw [sort3Fast_eq, sort3Fast_eq, sort3_comm23]

private lemma forb4_19_sym12 (a b c : ℕ) : forb4_19 b a c = forb4_19 a b c := by
  unfold forb4_19; dsimp only; rw [sort3Fast_eq, sort3Fast_eq, sort3_comm12]

private lemma forb4_20_sym12 (a b c : ℕ) : forb4_20 b a c = forb4_20 a b c := by
  unfold forb4_20; dsimp only; rw [sort3Fast_eq, sort3Fast_eq, sort3_comm12]

private def checkCoupledForbClamped (n R₁ M : ℕ) (forbidden : ℕ → ℕ → ℕ → Bool) (yQ yC muX muForb :
  ℤ)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ) : Bool :=
  (List.range (M / 3 + 1)).all fun x =>
    let yLo := natMax x (M - R₁ - x)
    let yHi := (M - x) / 2
    (List.range (yHi + 1 - yLo)).all fun d =>
      let y := yLo + d
      let z := M - x - y
      let v := coupledHyperplaneValFast n yQ yC wCnt wPC wQ wC x y z
      intBle muX v && (!(forbidden x y z) || intBle muForb v)

private lemma coupled_forb_of_check {n R₁ M : ℕ} {forbidden : ℕ → ℕ → ℕ → Bool}
    (hf12 : ∀ a b c : ℕ, forbidden b a c = forbidden a b c)
    (hf23 : ∀ a b c : ℕ, forbidden a b c = forbidden a c b)
    {yQ yC muX muForb : ℤ} {wCnt wPC : ℕ × ℕ × ℕ → ℤ} {wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ}
    (hcheck : checkCoupledForbClamped n R₁ M forbidden yQ yC muX muForb wCnt wPC wQ wC = true) :
    ∀ a0 a1 a2 : Fin (R₁ + 1), a0.val + a1.val + a2.val = M →
      muX ≤ coupledHyperplaneVal n yQ yC wCnt wPC wQ wC a0.val a1.val a2.val ∧
      (forbidden a0.val a1.val a2.val = false ∨
       muForb ≤ coupledHyperplaneVal n yQ yC wCnt wPC wQ wC a0.val a1.val a2.val) := by
  have hord : ∀ x y z : ℕ, x ≤ y → y ≤ z → z ≤ R₁ → x + y + z = M →
      muX ≤ coupledHyperplaneVal n yQ yC wCnt wPC wQ wC x y z ∧
      (forbidden x y z = false ∨ muForb ≤ coupledHyperplaneVal n yQ yC wCnt wPC wQ wC x y z) := by
    intro x y z hxy hyz hzR hxyz
    unfold checkCoupledForbClamped at hcheck
    rw [List.all_eq_true] at hcheck
    have hx := hcheck x (List.mem_range.mpr (by omega))
    dsimp only at hx
    rw [natMax_eq, List.all_eq_true] at hx
    let yLo := max x (M - R₁ - x)
    have hd := hx (y - yLo) (List.mem_range.mpr (by dsimp [yLo]; omega))
    have hy_eq : yLo + (y - yLo) = y := by dsimp [yLo]; omega
    have hz_eq : M - x - y = z := by omega
    rw [hy_eq, hz_eq] at hd
    simp only [Bool.and_eq_true, Bool.or_eq_true, intBle_eq_true_iff, coupledHyperplaneValFast_eq]
      at hd
    refine ⟨hd.1, ?_⟩
    rcases hd.2 with hnot | hmf
    · left; revert hnot; cases forbidden x y z <;> simp
    · right; exact hmf
  intro a0 a1 a2 hsum
  have ha0 : a0.val ≤ R₁ := Nat.lt_succ_iff.mp a0.isLt
  have ha1 : a1.val ≤ R₁ := Nat.lt_succ_iff.mp a1.isLt
  have ha2 : a2.val ≤ R₁ := Nat.lt_succ_iff.mp a2.isLt
  by_cases h01 : a0.val ≤ a1.val
  · by_cases h12 : a1.val ≤ a2.val
    · exact hord a0.val a1.val a2.val h01 h12 ha2 hsum
    · by_cases h02 : a0.val ≤ a2.val
      · rw [← coupledHyperplaneVal_comm23, hf23]
        exact hord a0.val a2.val a1.val h02 (by omega) ha1 (by omega)
      · rw [← coupledHyperplaneVal_comm23, ← coupledHyperplaneVal_comm12, hf23, ← hf12]
        exact hord a2.val a0.val a1.val (by omega) h01 ha1 (by omega)
  · by_cases h02 : a0.val ≤ a2.val
    · rw [← coupledHyperplaneVal_comm12, ← hf12]
      exact hord a1.val a0.val a2.val (by omega) h02 ha2 (by omega)
    · by_cases h12 : a1.val ≤ a2.val
      · rw [← coupledHyperplaneVal_comm12, ← coupledHyperplaneVal_comm23, ← hf12, hf23]
        exact hord a1.val a2.val a0.val h12 (by omega) ha0 (by omega)
      · rw [← coupledHyperplaneVal_comm12, ← coupledHyperplaneVal_comm23, ←
        coupledHyperplaneVal_comm12, ← hf12, hf23, ← hf12]
        exact hord a2.val a1.val a0.val (by omega) (by omega) ha0 (by omega)

private lemma exclude_via_sym {n R₁ R₂ M : ℕ}
    (hu₂ : UpperBound n R₂) (hu₁ : UpperBound (n + 1) R₁)
    (validLine : ℕ → ℕ → ℕ → Bool)
    (hsym : ∀ a b c : ℕ,
      validLine a b c = validLine a c b ∧ validLine a b c = validLine b a c ∧
      validLine a b c = validLine b c a ∧ validLine a b c = validLine c a b ∧
      validLine a b c = validLine c b a)
    (hsub : ∀ (s' : Finset (Point (n + 1))), IsCap s' →
      ∀ γ' : Point (n + 1), γ' ≠ 0 →
        validLine (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card = true)
    (forbidden : ℕ → ℕ → ℕ → Bool)
    (hforb_swap : ∀ a b c : ℕ, forbidden a b c = forbidden a c b)
    (hLineSum : ∀ c0 c1 c2 : Fin (R₂ + 1),
      validLine c0.val c1.val c2.val = true → c0.val + c1.val + c2.val ≤ R₁)
    (sortedPencils : List (ℕ × ℕ × ℕ))
    (sortedRowsBySum rowsBySum : ℕ → List (ℕ × ℕ × ℕ))
    (hSortedPencils : ∀ a0 a1 a2 : Fin (R₁ + 1),
      a0.val ≤ a1.val → a1.val ≤ a2.val → a0.val + a1.val + a2.val = M →
      (a0.val, a1.val, a2.val) ∈ sortedPencils)
    (hSortedRows : ∀ c0 c1 c2 : Fin (R₂ + 1),
      c0.val ≤ c1.val → c1.val ≤ c2.val → validLine c0.val c1.val c2.val = true →
      (c0.val, c1.val, c2.val) ∈ sortedRowsBySum (c0.val + c1.val + c2.val))
    (hRows : ∀ c0 c1 c2 : Fin (R₂ + 1),
      validLine c0.val c1.val c2.val = true →
      (c0.val, c1.val, c2.val) ∈ rowsBySum (c0.val + c1.val + c2.val))
    (yQ yC muX muForb muZ : ℤ)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (hX : ∀ a0 a1 a2 : Fin (R₁ + 1),
      a0.val + a1.val + a2.val = M →
      muX ≤ coupledHyperplaneVal n yQ yC wCnt wPC wQ wC a0.val a1.val a2.val ∧
      (forbidden a0.val a1.val a2.val = false ∨
       muForb ≤ coupledHyperplaneVal n yQ yC wCnt wPC wQ wC a0.val a1.val a2.val))
    (hZ_check : checkGridsSymClamped R₁ R₂ M validLine sortedPencils sortedRowsBySum rowsBySum muZ
      wCnt wPC wQ wC = true)
    (hstrict :
      yQ * ((3 ^ (n + 1) - 1 : ℤ) * (M : ℤ) ^ 2 + 2 * (3 ^ (n + 1) : ℤ) * (M : ℤ)) +
      yC * (2 * ((3 ^ (n + 2) : ℤ) * (M : ℤ) - (M : ℤ) ^ 3)) <
      2 * muForb + (3 ^ (n + 2) - 3 : ℤ) * muX +
      (3 ^ (n + 2) - 1 : ℤ) * (3 ^ (n + 2) - 3 : ℤ) * muZ) :
    ∀ (s : Finset (Point (n + 2))), IsCap s → s.card = M →
      ∀ γ₀ : Point (n + 2), γ₀ ≠ 0 →
        forbidden (fiber s γ₀ 0).card (fiber s γ₀ 1).card (fiber s γ₀ 2).card = false := by
  intro s hs hcard γ₀ hγ₀
  by_contra hnot
  have hforb0 := Bool.eq_true_of_not_eq_false hnot
  let D₁ := univ.erase (0 : Point (n + 2))
  let D₂ := indepPairs (n + 2)
  let V (α : Point (n + 2)) : ℤ :=
    coupledHyperplaneVal n yQ yC wCnt wPC wQ wC (fiber s α 0).card (fiber s α 1).card (fiber s α
      2).card
  have hV_all : ∀ α ∈ D₁, muX ≤ V α ∧
      (forbidden (fiber s α 0).card (fiber s α 1).card (fiber s α 2).card = false ∨ muForb ≤ V α)
        := by
    intro α hα; have hα0 := (mem_erase.mp hα).1
    exact hX ⟨_, Nat.lt_succ_of_le (fiber_upperBound hu₁ hs hα0 0)⟩
             ⟨_, Nat.lt_succ_of_le (fiber_upperBound hu₁ hs hα0 1)⟩
             ⟨_, Nat.lt_succ_of_le (fiber_upperBound hu₁ hs hα0 2)⟩
             ((fiber_card_sum s α).trans hcard)
  have hγ₀_mem : γ₀ ∈ D₁ := mem_erase.mpr ⟨hγ₀, mem_univ _⟩
  have h2γ_mem : γ₀ + γ₀ ∈ D₁.erase γ₀ :=
    mem_erase.mpr ⟨point_double_ne_self hγ₀, mem_erase.mpr ⟨point_double_ne_zero hγ₀, mem_univ _⟩⟩
  have hforb2 : forbidden (fiber s (γ₀ + γ₀) 0).card (fiber s (γ₀ + γ₀) 1).card (fiber s (γ₀ + γ₀)
    2).card = true := by
    rw [fiber_double_zero, fiber_double_one, fiber_double_two, ← hforb_swap]; exact hforb0
  have hV1 : muForb ≤ V γ₀ := by
    rcases (hV_all γ₀ hγ₀_mem).2 with hf | hm
    · rw [hforb0] at hf; cases hf
    · exact hm
  have hV2 : muForb ≤ V (γ₀ + γ₀) := by
    rcases (hV_all (γ₀ + γ₀) (mem_erase.mp h2γ_mem).2).2 with hf | hm
    · rw [hforb2] at hf; cases hf
    · exact hm
  let R_set := (D₁.erase γ₀).erase (γ₀ + γ₀)
  have hsum_split : ∑ α ∈ D₁, V α = V γ₀ + V (γ₀ + γ₀) + ∑ α ∈ R_set, V α := by
    have s1 := add_sum_erase D₁ V hγ₀_mem; have s2 := add_sum_erase (D₁.erase γ₀) V h2γ_mem; dsimp
      [R_set]; omega
  have hR_card : (R_set.card : ℤ) = 3 ^ (n + 2) - 3 := (cast_card_extDuals n hγ₀).trans (by ring)
  have hR_ge : (3 ^ (n + 2) - 3 : ℤ) * muX ≤ ∑ α ∈ R_set, V α := by
    rw [← hR_card, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun α hα => (hV_all α (mem_erase.mp (mem_erase.mp hα).2).2).1
  have hsumX : 2 * muForb + (3 ^ (n + 2) - 3 : ℤ) * muX ≤ ∑ α ∈ D₁, V α := by rw [hsum_split]; omega
  have hZ_pt := gridDualVal_ge_of_checkGridsSymClamped validLine hsym hLineSum sortedPencils
    sortedRowsBySum rowsBySum hSortedPencils hSortedRows hRows muZ wCnt wPC wQ wC hZ_check
  have hcell_le {α β : Point (n + 2)} (hind : IsIndepPair α β) (i j : ZMod 3) :
      (cell s α β i j).card ≤ R₂ := by
    let bnd (a b c : ℕ) : Bool := decide (a ≤ R₂ ∧ b ≤ R₂ ∧ c ≤ R₂)
    have hsym_b : ∀ a b c : ℕ, bnd a b c = bnd a c b ∧ bnd a b c = bnd b a c ∧
        bnd a b c = bnd b c a ∧ bnd a b c = bnd c a b ∧ bnd a b c = bnd c b a := by
      intro a b c
      simp only [bnd, decide_eq_decide]
      tauto
    have hsub_b : ∀ (s' : Finset (Point (n + 1))), IsCap s' → ∀ γ' : Point (n + 1), γ' ≠ 0 →
        bnd (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card = true := fun s' hs' γ'
          hγ' => by
      simp only [bnd, decide_eq_true_eq]
      exact ⟨fiber_upperBound hu₂ hs' hγ' 0, fiber_upperBound hu₂ hs' hγ' 1, fiber_upperBound hu₂
        hs' hγ' 2⟩
    have hrow := row_inherits_subcap_predicate bnd hsym_b hsub_b hs hind i
    simp only [bnd, decide_eq_true_eq] at hrow
    rcases (by decide : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2) j with rfl | rfl | rfl
    · exact hrow.1
    · exact hrow.2.1
    · exact hrow.2.2
  have hsumZ : (D₂.card : ℤ) * muZ ≤
      ∑ p ∈ D₂, gridDualVal wCnt wPC wQ wC
        (cell s p.1 p.2 0 0).card (cell s p.1 p.2 0 1).card (cell s p.1 p.2 0 2).card
        (cell s p.1 p.2 1 0).card (cell s p.1 p.2 1 1).card (cell s p.1 p.2 1 2).card
        (cell s p.1 p.2 2 0).card (cell s p.1 p.2 2 1).card (cell s p.1 p.2 2 2).card := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun ⟨α, β⟩ hp => ?_
    have hind : IsIndepPair α β := (mem_filter.mp hp).2
    have h12 : all12LinesValid validLine
        (cell s α β 0 0).card (cell s α β 0 1).card (cell s α β 0 2).card
        (cell s α β 1 0).card (cell s α β 1 1).card (cell s α β 1 2).card
        (cell s α β 2 0).card (cell s α β 2 1).card (cell s α β 2 2).card = true := by
      unfold all12LinesValid
      have r0 := row_inherits_subcap_predicate validLine hsym hsub hs hind 0
      have r1 := row_inherits_subcap_predicate validLine hsym hsub hs hind 1
      have r2 := row_inherits_subcap_predicate validLine hsym hsub hs hind 2
      have k0 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_swap hind) 0
      have k1 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_swap hind) 1
      have k2 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_swap hind) 2
      simp only [cell_swap] at k0 k1 k2
      have d0 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_shear hind) 0
      have d1 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_shear hind) 1
      have d2 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_shear hind) 2
      simp only [cell_shear,
        show (0 : ZMod 3) - 0 = 0 by decide, show (0 : ZMod 3) - 1 = 2 by decide, show (0 : ZMod 3)
          - 2 = 1 by decide,
        show (1 : ZMod 3) - 0 = 1 by decide, show (1 : ZMod 3) - 1 = 0 by decide, show (1 : ZMod 3)
          - 2 = 2 by decide,
        show (2 : ZMod 3) - 0 = 2 by decide, show (2 : ZMod 3) - 1 = 1 by decide, show (2 : ZMod 3)
          - 2 = 0 by decide] at d0 d1 d2
      have g0 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_shear2 hind) 0
      have g1 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_shear2 hind) 1
      have g2 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_shear2 hind) 2
      simp only [cell_shear2,
        show (0 : ZMod 3) + 0 = 0 by decide, show (0 : ZMod 3) + 1 = 1 by decide, show (0 : ZMod 3)
          + 2 = 2 by decide,
        show (1 : ZMod 3) + 0 = 1 by decide, show (1 : ZMod 3) + 1 = 2 by decide, show (1 : ZMod 3)
          + 2 = 0 by decide,
        show (2 : ZMod 3) + 0 = 2 by decide, show (2 : ZMod 3) + 1 = 0 by decide, show (2 : ZMod 3)
          + 2 = 1 by decide] at g0 g1 g2
      simp [r0, r1, r2, k0, k1, k2, d0, d1, d2, g0, g1, g2]
    exact hZ_pt ⟨_, Nat.lt_succ_of_le (hcell_le hind 0 0)⟩ ⟨_, Nat.lt_succ_of_le (hcell_le hind 0
      1)⟩
      ⟨_, Nat.lt_succ_of_le (hcell_le hind 0 2)⟩ ⟨_, Nat.lt_succ_of_le (hcell_le hind 1 0)⟩
      ⟨_, Nat.lt_succ_of_le (hcell_le hind 1 1)⟩ ⟨_, Nat.lt_succ_of_le (hcell_le hind 1 2)⟩
      ⟨_, Nat.lt_succ_of_le (hcell_le hind 2 0)⟩ ⟨_, Nat.lt_succ_of_le (hcell_le hind 2 1)⟩
      ⟨_, Nat.lt_succ_of_le (hcell_le hind 2 2)⟩ ((cell_grid_sum s α β).trans hcard) h12
  let P0 (α β : Point (n + 2)) : ℤ :=
    pencilDualVal wCnt wPC wQ wC
      (cell s α β 0 0).card (cell s α β 0 1).card (cell s α β 0 2).card
      (cell s α β 1 0).card (cell s α β 1 1).card (cell s α β 1 2).card
      (cell s α β 2 0).card (cell s α β 2 1).card (cell s α β 2 2).card
  have hp1_eq : ∀ p ∈ D₂, pencilDualVal wCnt wPC wQ wC
      (cell s p.1 p.2 0 0).card (cell s p.1 p.2 1 0).card (cell s p.1 p.2 2 0).card
      (cell s p.1 p.2 0 1).card (cell s p.1 p.2 1 1).card (cell s p.1 p.2 2 1).card
      (cell s p.1 p.2 0 2).card (cell s p.1 p.2 1 2).card (cell s p.1 p.2 2 2).card = P0 p.2 p.1 :=
        by
    intro ⟨α, β⟩ _; dsimp [P0]; simp only [cell_swap]
  have hp2_eq : ∀ p ∈ D₂, pencilDualVal wCnt wPC wQ wC
      (cell s p.1 p.2 0 0).card (cell s p.1 p.2 2 1).card (cell s p.1 p.2 1 2).card
      (cell s p.1 p.2 1 0).card (cell s p.1 p.2 0 1).card (cell s p.1 p.2 2 2).card
      (cell s p.1 p.2 2 0).card (cell s p.1 p.2 1 1).card (cell s p.1 p.2 0 2).card = P0 (p.1 +
        p.2) p.2 := by
    intro ⟨α, β⟩ _; dsimp [P0]
    simp only [cell_shear,
      show (0 : ZMod 3) - 0 = 0 by decide, show (0 : ZMod 3) - 1 = 2 by decide, show (0 : ZMod 3) -
        2 = 1 by decide,
      show (1 : ZMod 3) - 0 = 1 by decide, show (1 : ZMod 3) - 1 = 0 by decide, show (1 : ZMod 3) -
        2 = 2 by decide,
      show (2 : ZMod 3) - 0 = 2 by decide, show (2 : ZMod 3) - 1 = 1 by decide, show (2 : ZMod 3) -
        2 = 0 by decide]
  have hp3_eq : ∀ p ∈ D₂, pencilDualVal wCnt wPC wQ wC
      (cell s p.1 p.2 0 0).card (cell s p.1 p.2 1 1).card (cell s p.1 p.2 2 2).card
      (cell s p.1 p.2 1 0).card (cell s p.1 p.2 2 1).card (cell s p.1 p.2 0 2).card
      (cell s p.1 p.2 2 0).card (cell s p.1 p.2 0 1).card (cell s p.1 p.2 1 2).card = P0 (p.1 +
        (p.2 + p.2)) p.2 := by
    intro ⟨α, β⟩ _; dsimp [P0]
    simp only [cell_shear2,
      show (0 : ZMod 3) + 0 = 0 by decide, show (0 : ZMod 3) + 1 = 1 by decide, show (0 : ZMod 3) +
        2 = 2 by decide,
      show (1 : ZMod 3) + 0 = 1 by decide, show (1 : ZMod 3) + 1 = 2 by decide, show (1 : ZMod 3) +
        2 = 0 by decide,
      show (2 : ZMod 3) + 0 = 2 by decide, show (2 : ZMod 3) + 1 = 0 by decide, show (2 : ZMod 3) +
        2 = 1 by decide]
  have hZ_total : ∑ p ∈ D₂, gridDualVal wCnt wPC wQ wC
      (cell s p.1 p.2 0 0).card (cell s p.1 p.2 0 1).card (cell s p.1 p.2 0 2).card
      (cell s p.1 p.2 1 0).card (cell s p.1 p.2 1 1).card (cell s p.1 p.2 1 2).card
      (cell s p.1 p.2 2 0).card (cell s p.1 p.2 2 1).card (cell s p.1 p.2 2 2).card =
      4 * ∑ α ∈ D₁, ∑ β ∈ extDuals α, P0 α β := by
    unfold gridDualVal; simp only [sum_add_distrib]
    rw [sum_congr rfl hp1_eq, sum_congr rfl hp2_eq, sum_congr rfl hp3_eq]
    dsimp [D₂]; rw [sum_indepPairs_swap P0, sum_indepPairs_shear P0, sum_indepPairs_shear2 P0,
      sum_indepPairs P0]
    dsimp [D₁]; ring
  have hcancel : (∑ α ∈ D₁, V α) + (4 * ∑ α ∈ D₁, ∑ β ∈ extDuals α, P0 α β) =
      yQ * ((3 ^ (n + 1) - 1 : ℤ) * (M : ℤ) ^ 2 + 2 * (3 ^ (n + 1) : ℤ) * (M : ℤ)) +
      yC * (2 * ((3 ^ (n + 2) : ℤ) * (M : ℤ) - (M : ℤ) ^ 3)) := by
    rw [mul_sum, ← sum_add_distrib]
    have hterm : ∀ α ∈ D₁, V α + 4 * ∑ β ∈ extDuals α, P0 α β =
        yQ * (fiberZ s α 0 ^ 2 + fiberZ s α 1 ^ 2 + fiberZ s α 2 ^ 2) +
        yC * phi3 (fiberZ s α 0) (fiberZ s α 1) (fiberZ s α 2) := by
      intro α hα; dsimp [V, P0]
      rw [sum_extDuals_pencilDualVal hs wCnt wPC wQ wC (mem_erase.mp hα).1]
      unfold coupledHyperplaneVal fiberZ; ring
    rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum]
    dsimp [D₁]; rw [hyperplane_quadratic_sum s, hyperplane_cubic_sum hs, hcard]
  have hcomb := add_le_add hsumX hsumZ
  rw [hZ_total, hcancel] at hcomb
  dsimp [D₂] at hcomb
  rw [cast_card_indepPairs n] at hcomb
  omega

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma no_forb4_19 : ∀ (s : Finset (Point 4)), IsCap s → s.card = 19 →
    ∀ γ₀ : Point 4, γ₀ ≠ 0 →
      forb4_19 (fiber s γ₀ 0).card (fiber s γ₀ 1).card (fiber s γ₀ 2).card = false :=
  exclude_via_sym (n := 2) (R₁ := 9) (R₂ := 4) (M := 19)
    upperBound_2 upperBound_3 validLine3Clean validLine3Clean_sym validLine3Clean_holds
    forb4_19 forb4_19_swap (by decide) cert4_f19_sortedPencils vl3Clean_sortedRows vl3Clean_rows
    (by
      simp only [← List.contains_iff_mem]
      decide +kernel)
    (by
      simp only [← List.contains_iff_mem]
      decide +kernel)
    (by
      simp only [← List.contains_iff_mem]
      decide +kernel)
    10000 (-10000) (-52964160) (-51609984) 712532
    cert4_f19_wCnt cert4_f19_wPC cert4_f19_wQ cert4_f19_wC
    (coupled_forb_of_check forb4_19_sym12 forb4_19_swap rfl) rfl (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma no_forb4_20 : ∀ (s : Finset (Point 4)), IsCap s → s.card = 20 →
    ∀ γ₀ : Point 4, γ₀ ≠ 0 →
      forb4_20 (fiber s γ₀ 0).card (fiber s γ₀ 1).card (fiber s γ₀ 2).card = false :=
  exclude_via_sym (n := 2) (R₁ := 9) (R₂ := 4) (M := 20)
    upperBound_2 upperBound_3 validLine3Clean validLine3Clean_sym validLine3Clean_holds
    forb4_20 forb4_20_swap (by decide) cert4_f20_sortedPencils vl3Clean_sortedRows vl3Clean_rows
    (by
      simp only [← List.contains_iff_mem]
      decide +kernel)
    (by
      simp only [← List.contains_iff_mem]
      decide +kernel)
    (by
      simp only [← List.contains_iff_mem]
      decide +kernel)
    1000 1000 (-13088800) (-9318496) 167358
    cert4_f20_wCnt cert4_f20_wPC cert4_f20_wQ cert4_f20_wC
    (coupled_forb_of_check forb4_20_sym12 forb4_20_swap rfl) rfl (by decide)

private def validLine4Clean (a b c : ℕ) : Bool :=
  Nat.ble a 9 && Nat.ble b 9 && Nat.ble c 9 && Nat.ble (a + b + c) 20 &&
  !(Nat.beq (a + b + c) 19 && forb4_19 a b c) &&
  !(Nat.beq (a + b + c) 20 && forb4_20 a b c)

private lemma validLine4Clean_sym (a b c : ℕ) :
    validLine4Clean a b c = validLine4Clean a c b ∧
    validLine4Clean a b c = validLine4Clean b a c ∧
    validLine4Clean a b c = validLine4Clean b c a ∧
    validLine4Clean a b c = validLine4Clean c a b ∧
    validLine4Clean a b c = validLine4Clean c b a := by
  have s12 : sort3Fast b a c = sort3Fast a b c := by rw [sort3Fast_eq, sort3Fast_eq, sort3_comm12]
  have s23 : sort3Fast a c b = sort3Fast a b c := by rw [sort3Fast_eq, sort3Fast_eq, sort3_comm23]
  have s13 : sort3Fast c b a = sort3Fast a b c := by rw [sort3Fast_eq, sort3Fast_eq, sort3_comm13]
  have sbca : sort3Fast b c a = sort3Fast a b c := by rw [sort3Fast_eq, sort3Fast_eq, sort3_comm23,
    sort3_comm12]
  have scab : sort3Fast c a b = sort3Fast a b c := by rw [sort3Fast_eq, sort3Fast_eq, sort3_comm12,
    sort3_comm23]
  unfold validLine4Clean forb4_19 forb4_20
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e1 : a + c + b = a + b + c := by omega
    have d1 : (Nat.ble a 9 && Nat.ble c 9 && Nat.ble b 9 && Nat.ble (a + c + b) 20) =
              (Nat.ble a 9 && Nat.ble b 9 && Nat.ble c 9 && Nat.ble (a + b + c) 20) := by
      apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Nat.ble_eq]; omega
    rw [d1, e1, s23]
  · have e1 : b + a + c = a + b + c := by omega
    have d1 : (Nat.ble b 9 && Nat.ble a 9 && Nat.ble c 9 && Nat.ble (b + a + c) 20) =
              (Nat.ble a 9 && Nat.ble b 9 && Nat.ble c 9 && Nat.ble (a + b + c) 20) := by
      apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Nat.ble_eq]; omega
    rw [d1, e1, s12]
  · have e1 : b + c + a = a + b + c := by omega
    have d1 : (Nat.ble b 9 && Nat.ble c 9 && Nat.ble a 9 && Nat.ble (b + c + a) 20) =
              (Nat.ble a 9 && Nat.ble b 9 && Nat.ble c 9 && Nat.ble (a + b + c) 20) := by
      apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Nat.ble_eq]; omega
    rw [d1, e1, sbca]
  · have e1 : c + a + b = a + b + c := by omega
    have d1 : (Nat.ble c 9 && Nat.ble a 9 && Nat.ble b 9 && Nat.ble (c + a + b) 20) =
              (Nat.ble a 9 && Nat.ble b 9 && Nat.ble c 9 && Nat.ble (a + b + c) 20) := by
      apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Nat.ble_eq]; omega
    rw [d1, e1, scab]
  · have e1 : c + b + a = a + b + c := by omega
    have d1 : (Nat.ble c 9 && Nat.ble b 9 && Nat.ble a 9 && Nat.ble (c + b + a) 20) =
              (Nat.ble a 9 && Nat.ble b 9 && Nat.ble c 9 && Nat.ble (a + b + c) 20) := by
      apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Nat.ble_eq]; omega
    rw [d1, e1, s13]

private lemma validLine4Clean_holds (s' : Finset (Point 4)) (hs' : IsCap s')
    (γ' : Point 4) (hγ' : γ' ≠ 0) :
    validLine4Clean (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card = true := by
  unfold validLine4Clean
  have h0 := fiber_upperBound upperBound_3 hs' hγ' 0
  have h1 := fiber_upperBound upperBound_3 hs' hγ' 1
  have h2 := fiber_upperBound upperBound_3 hs' hγ' 2
  have hsum := fiber_card_sum s' γ'
  have hle20 := upperBound_4 s' hs'
  have hb : (Nat.ble (fiber s' γ' 0).card 9 && Nat.ble (fiber s' γ' 1).card 9 &&
      Nat.ble (fiber s' γ' 2).card 9 && Nat.ble ((fiber s' γ' 0).card + (fiber s' γ' 1).card +
        (fiber s' γ' 2).card) 20) = true := by
    simp only [Bool.and_eq_true, Nat.ble_eq]; omega
  rw [hb, Bool.true_and]
  have hn19 : (Nat.beq ((fiber s' γ' 0).card + (fiber s' γ' 1).card + (fiber s' γ' 2).card) 19 &&
      forb4_19 (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card) = false := by
    by_cases hc19 : s'.card = 19
    · rw [no_forb4_19 s' hs' hc19 γ' hγ', Bool.and_false]
    · have : Nat.beq ((fiber s' γ' 0).card + (fiber s' γ' 1).card + (fiber s' γ' 2).card) 19 =
      false :=
        nat_beq_false_of_ne (by omega)
      rw [this, Bool.false_and]
  have hn20 : (Nat.beq ((fiber s' γ' 0).card + (fiber s' γ' 1).card + (fiber s' γ' 2).card) 20 &&
      forb4_20 (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card) = false := by
    by_cases hc20 : s'.card = 20
    · rw [no_forb4_20 s' hs' hc20 γ' hγ', Bool.and_false]
    · have : Nat.beq ((fiber s' γ' 0).card + (fiber s' γ' 1).card + (fiber s' γ' 2).card) 20 =
      false :=
        nat_beq_false_of_ne (by omega)
      rw [this, Bool.false_and]
  simp [hn19, hn20]

private def genSortedPencils (R₁ M : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (M / 3 + 1)).flatMap fun x =>
    let yLo := natMax x (M - R₁ - x)
    let yHi := (M - x) / 2
    (List.range (yHi + 1 - yLo)).map fun d =>
      let y := yLo + d
      (x, y, M - x - y)

private lemma mem_genSortedPencils {R₁ M : ℕ} (a0 a1 a2 : Fin (R₁ + 1))
    (h01 : a0.val ≤ a1.val) (h12 : a1.val ≤ a2.val) (hsum : a0.val + a1.val + a2.val = M) :
    (a0.val, a1.val, a2.val) ∈ genSortedPencils R₁ M := by
  have ha2 : a2.val ≤ R₁ := Nat.lt_succ_iff.mp a2.isLt
  unfold genSortedPencils
  rw [List.mem_flatMap]
  refine ⟨a0.val, List.mem_range.mpr (by omega), ?_⟩
  dsimp only
  rw [natMax_eq, List.mem_map]
  let yLo := max a0.val (M - R₁ - a0.val)
  refine ⟨a1.val - yLo, List.mem_range.mpr (by dsimp [yLo]; omega), ?_⟩
  have hy : yLo + (a1.val - yLo) = a1.val := by dsimp [yLo]; omega
  have hz : M - a0.val - a1.val = a2.val := by omega
  simp [yLo, hy, hz]

private lemma validLine4Clean_sum_le (c0 c1 c2 : Fin 10)
    (h : validLine4Clean c0.val c1.val c2.val = true) : c0.val + c1.val + c2.val ≤ 20 := by
  unfold validLine4Clean at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  exact h.1.1.2

private def memTripleList (x y z : ℕ) (l : List (ℕ × ℕ × ℕ)) : Bool :=
  l.any fun p => Nat.beq p.1 x && Nat.beq p.2.1 y && Nat.beq p.2.2 z

private lemma mem_of_memTripleList {x y z : ℕ} {l : List (ℕ × ℕ × ℕ)}
    (h : memTripleList x y z l = true) : (x, y, z) ∈ l := by
  unfold memTripleList at h
  rw [List.any_eq_true] at h
  rcases h with ⟨⟨a, b, c⟩, hm, heq⟩
  simp only [Bool.and_eq_true, Nat.beq_eq] at heq
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
  exact hm

private def checkSortedRowsTable (R₂ : ℕ) (validLine : ℕ → ℕ → ℕ → Bool)
    (sortedRowsBySum : ℕ → List (ℕ × ℕ × ℕ)) : Bool :=
  (List.range (R₂ + 1)).all fun a =>
    (List.range (R₂ + 1 - a)).all fun d1 =>
      let b := a + d1
      (List.range (R₂ + 1 - b)).all fun d2 =>
        let c := b + d2
        if validLine a b c then memTripleList a b c (sortedRowsBySum (a + b + c)) else true

private lemma sortedRows_of_check {R₂ : ℕ} {validLine : ℕ → ℕ → ℕ → Bool}
    {sortedRowsBySum : ℕ → List (ℕ × ℕ × ℕ)}
    (hc : checkSortedRowsTable R₂ validLine sortedRowsBySum = true) :
    ∀ c0 c1 c2 : Fin (R₂ + 1),
      c0.val ≤ c1.val → c1.val ≤ c2.val → validLine c0.val c1.val c2.val = true →
      (c0.val, c1.val, c2.val) ∈ sortedRowsBySum (c0.val + c1.val + c2.val) := by
  intro c0 c1 c2 h01 h12 hvl
  have hc2 : c2.val ≤ R₂ := Nat.lt_succ_iff.mp c2.isLt
  unfold checkSortedRowsTable at hc
  rw [List.all_eq_true] at hc
  have s1 := hc c0.val (List.mem_range.mpr (by omega))
  dsimp only at s1; rw [List.all_eq_true] at s1
  have s2 := s1 (c1.val - c0.val) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at s2
  have hb : c0.val + (c1.val - c0.val) = c1.val := by omega
  rw [hb] at s2
  have s3 := s2 (c2.val - c1.val) (List.mem_range.mpr (by omega))
  have hc' : c1.val + (c2.val - c1.val) = c2.val := by omega
  rw [hc', hvl] at s3
  simp only [↓reduceIte] at s3
  exact mem_of_memTripleList s3

private def checkAllRowsTable (R₂ : ℕ) (validLine : ℕ → ℕ → ℕ → Bool)
    (rowsBySum : ℕ → List (ℕ × ℕ × ℕ)) : Bool :=
  (List.range (R₂ + 1)).all fun a =>
    (List.range (R₂ + 1)).all fun b =>
      (List.range (R₂ + 1)).all fun c =>
        if validLine a b c then memTripleList a b c (rowsBySum (a + b + c)) else true

private lemma allRows_of_check {R₂ : ℕ} {validLine : ℕ → ℕ → ℕ → Bool}
    {rowsBySum : ℕ → List (ℕ × ℕ × ℕ)}
    (hc : checkAllRowsTable R₂ validLine rowsBySum = true) :
    ∀ c0 c1 c2 : Fin (R₂ + 1),
      validLine c0.val c1.val c2.val = true →
      (c0.val, c1.val, c2.val) ∈ rowsBySum (c0.val + c1.val + c2.val) := by
  intro c0 c1 c2 hvl
  unfold checkAllRowsTable at hc
  rw [List.all_eq_true] at hc
  have s1 := hc c0.val (List.mem_range.mpr c0.isLt)
  rw [List.all_eq_true] at s1
  have s2 := s1 c1.val (List.mem_range.mpr c1.isLt)
  rw [List.all_eq_true] at s2
  have s3 := s2 c2.val (List.mem_range.mpr c2.isLt)
  rw [hvl] at s3; simp only [↓reduceIte] at s3
  exact mem_of_memTripleList s3

private lemma checkGrids_cons {R₁ R₂ M : ℕ} {validLine : ℕ → ℕ → ℕ → Bool}
    {p : ℕ × ℕ × ℕ} {ps : List (ℕ × ℕ × ℕ)}
    {sortedRowsBySum rowsBySum : ℕ → List (ℕ × ℕ × ℕ)} {muZ : ℤ}
    {wCnt wPC : ℕ × ℕ × ℕ → ℤ} {wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ}
    (hp : checkGridsSymClamped R₁ R₂ M validLine [p] sortedRowsBySum rowsBySum muZ wCnt wPC wQ wC =
      true)
    (hps : checkGridsSymClamped R₁ R₂ M validLine ps sortedRowsBySum rowsBySum muZ wCnt wPC wQ wC =
      true) :
    checkGridsSymClamped R₁ R₂ M validLine (p :: ps) sortedRowsBySum rowsBySum muZ wCnt wPC wQ wC =
      true := by
  unfold checkGridsSymClamped at hp hps ⊢
  simp only [List.all_cons, List.all_nil, Bool.and_true] at hp
  simp only [List.all_cons, hp, hps, Bool.and_self]

-- The dimension-five certificate, checked one pencil at a time.

private def vl4Clean_sortedRows (s : ℕ) : List (ℕ × ℕ × ℕ) :=
  (if Nat.ble (s + 1) 10 then (if Nat.ble (s + 1) 5 then (if Nat.ble (s + 1) 2 then (if Nat.ble (s
    + 1) 1 then (if Nat.beq s 0 then [(0, 0, 0)] else []) else (if Nat.beq s 1 then [(0, 0, 1)]
    else [])) else (if Nat.ble (s + 1) 3 then (if Nat.beq s 2 then [(0, 0, 2), (0, 1, 1)] else [])
    else (if Nat.ble (s + 1) 4 then (if Nat.beq s 3 then [(0, 0, 3), (0, 1, 2), (1, 1, 1)] else
    []) else (if Nat.beq s 4 then [(0, 0, 4), (0, 1, 3), (0, 2, 2), (1, 1, 2)] else [])))) else
    (if Nat.ble (s + 1) 7 then (if Nat.ble (s + 1) 6 then (if Nat.beq s 5 then [(0, 0, 5), (0, 1,
    4), (0, 2, 3), (1, 1, 3), (1, 2, 2)] else []) else (if Nat.beq s 6 then [(0, 0, 6), (0, 1, 5),
    (0, 2, 4), (0, 3, 3), (1, 1, 4), (1, 2, 3), (2, 2, 2)] else [])) else (if Nat.ble (s + 1) 8
    then (if Nat.beq s 7 then [(0, 0, 7), (0, 1, 6), (0, 2, 5), (0, 3, 4), (1, 1, 5), (1, 2, 4),
    (1, 3, 3), (2, 2, 3)] else []) else (if Nat.ble (s + 1) 9 then (if Nat.beq s 8 then [(0, 0,
    8), (0, 1, 7), (0, 2, 6), (0, 3, 5), (0, 4, 4), (1, 1, 6), (1, 2, 5), (1, 3, 4), (2, 2, 4),
    (2, 3, 3)] else []) else (if Nat.beq s 9 then [(0, 0, 9), (0, 1, 8), (0, 2, 7), (0, 3, 6), (0,
    4, 5), (1, 1, 7), (1, 2, 6), (1, 3, 5), (1, 4, 4), (2, 2, 5), (2, 3, 4), (3, 3, 3)] else
    []))))) else (if Nat.ble (s + 1) 15 then (if Nat.ble (s + 1) 12 then (if Nat.ble (s + 1) 11
    then (if Nat.beq s 10 then [(0, 1, 9), (0, 2, 8), (0, 3, 7), (0, 4, 6), (0, 5, 5), (1, 1, 8),
    (1, 2, 7), (1, 3, 6), (1, 4, 5), (2, 2, 6), (2, 3, 5), (2, 4, 4), (3, 3, 4)] else []) else (if
    Nat.beq s 11 then [(0, 2, 9), (0, 3, 8), (0, 4, 7), (0, 5, 6), (1, 1, 9), (1, 2, 8), (1, 3,
    7), (1, 4, 6), (1, 5, 5), (2, 2, 7), (2, 3, 6), (2, 4, 5), (3, 3, 5), (3, 4, 4)] else []))
    else (if Nat.ble (s + 1) 13 then (if Nat.beq s 12 then [(0, 3, 9), (0, 4, 8), (0, 5, 7), (0,
    6, 6), (1, 2, 9), (1, 3, 8), (1, 4, 7), (1, 5, 6), (2, 2, 8), (2, 3, 7), (2, 4, 6), (2, 5, 5),
    (3, 3, 6), (3, 4, 5), (4, 4, 4)] else []) else (if Nat.ble (s + 1) 14 then (if Nat.beq s 13
    then [(0, 4, 9), (0, 5, 8), (0, 6, 7), (1, 3, 9), (1, 4, 8), (1, 5, 7), (1, 6, 6), (2, 2, 9),
    (2, 3, 8), (2, 4, 7), (2, 5, 6), (3, 3, 7), (3, 4, 6), (3, 5, 5), (4, 4, 5)] else []) else (if
    Nat.beq s 14 then [(0, 5, 9), (0, 6, 8), (0, 7, 7), (1, 4, 9), (1, 5, 8), (1, 6, 7), (2, 3,
    9), (2, 4, 8), (2, 5, 7), (2, 6, 6), (3, 3, 8), (3, 4, 7), (3, 5, 6), (4, 4, 6), (4, 5, 5)]
    else [])))) else (if Nat.ble (s + 1) 18 then (if Nat.ble (s + 1) 16 then (if Nat.beq s 15 then
    [(0, 6, 9), (0, 7, 8), (1, 5, 9), (1, 6, 8), (1, 7, 7), (2, 4, 9), (2, 5, 8), (2, 6, 7), (3,
    3, 9), (3, 4, 8), (3, 5, 7), (3, 6, 6), (4, 4, 7), (4, 5, 6), (5, 5, 5)] else []) else (if
    Nat.ble (s + 1) 17 then (if Nat.beq s 16 then [(0, 7, 9), (0, 8, 8), (1, 6, 9), (1, 7, 8), (2,
    5, 9), (2, 6, 8), (2, 7, 7), (3, 4, 9), (3, 5, 8), (3, 6, 7), (4, 4, 8), (4, 5, 7), (4, 6, 6),
    (5, 5, 6)] else []) else (if Nat.beq s 17 then [(0, 8, 9), (1, 7, 9), (1, 8, 8), (2, 6, 9),
    (2, 7, 8), (3, 5, 9), (3, 6, 8), (3, 7, 7), (4, 4, 9), (4, 5, 8), (4, 6, 7), (5, 5, 7), (5, 6,
    6)] else []))) else (if Nat.ble (s + 1) 19 then (if Nat.beq s 18 then [(0, 9, 9), (1, 8, 9),
    (2, 7, 9), (2, 8, 8), (3, 6, 9), (3, 7, 8), (4, 5, 9), (4, 6, 8), (4, 7, 7), (5, 5, 8), (5, 6,
    7), (6, 6, 6)] else []) else (if Nat.ble (s + 1) 20 then (if Nat.beq s 19 then [(1, 9, 9), (2,
    8, 9), (5, 6, 8), (6, 6, 7)] else []) else (if Nat.beq s 20 then [(2, 9, 9), (6, 6, 8)] else
    []))))))

private def vl4Clean_rows (s : ℕ) : List (ℕ × ℕ × ℕ) :=
  (if Nat.ble (s + 1) 10 then (if Nat.ble (s + 1) 5 then (if Nat.ble (s + 1) 2 then (if Nat.ble (s
    + 1) 1 then (if Nat.beq s 0 then [(0, 0, 0)] else []) else (if Nat.beq s 1 then [(0, 0, 1),
    (0, 1, 0), (1, 0, 0)] else [])) else (if Nat.ble (s + 1) 3 then (if Nat.beq s 2 then [(0, 0,
    2), (0, 2, 0), (2, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)] else []) else (if Nat.ble (s + 1) 4
    then (if Nat.beq s 3 then [(0, 0, 3), (0, 3, 0), (3, 0, 0), (0, 1, 2), (0, 2, 1), (1, 0, 2),
    (1, 2, 0), (2, 0, 1), (2, 1, 0), (1, 1, 1)] else []) else (if Nat.beq s 4 then [(0, 0, 4), (0,
    4, 0), (4, 0, 0), (0, 1, 3), (0, 3, 1), (1, 0, 3), (1, 3, 0), (3, 0, 1), (3, 1, 0), (0, 2, 2),
    (2, 0, 2), (2, 2, 0), (1, 1, 2), (1, 2, 1), (2, 1, 1)] else [])))) else (if Nat.ble (s + 1) 7
    then (if Nat.ble (s + 1) 6 then (if Nat.beq s 5 then [(0, 0, 5), (0, 5, 0), (5, 0, 0), (0, 1,
    4), (0, 4, 1), (1, 0, 4), (1, 4, 0), (4, 0, 1), (4, 1, 0), (0, 2, 3), (0, 3, 2), (2, 0, 3),
    (2, 3, 0), (3, 0, 2), (3, 2, 0), (1, 1, 3), (1, 3, 1), (3, 1, 1), (1, 2, 2), (2, 1, 2), (2, 2,
    1)] else []) else (if Nat.beq s 6 then [(0, 0, 6), (0, 6, 0), (6, 0, 0), (0, 1, 5), (0, 5, 1),
    (1, 0, 5), (1, 5, 0), (5, 0, 1), (5, 1, 0), (0, 2, 4), (0, 4, 2), (2, 0, 4), (2, 4, 0), (4, 0,
    2), (4, 2, 0), (0, 3, 3), (3, 0, 3), (3, 3, 0), (1, 1, 4), (1, 4, 1), (4, 1, 1), (1, 2, 3),
    (1, 3, 2), (2, 1, 3), (2, 3, 1), (3, 1, 2), (3, 2, 1), (2, 2, 2)] else [])) else (if Nat.ble
    (s + 1) 8 then (if Nat.beq s 7 then [(0, 0, 7), (0, 7, 0), (7, 0, 0), (0, 1, 6), (0, 6, 1),
    (1, 0, 6), (1, 6, 0), (6, 0, 1), (6, 1, 0), (0, 2, 5), (0, 5, 2), (2, 0, 5), (2, 5, 0), (5, 0,
    2), (5, 2, 0), (0, 3, 4), (0, 4, 3), (3, 0, 4), (3, 4, 0), (4, 0, 3), (4, 3, 0), (1, 1, 5),
    (1, 5, 1), (5, 1, 1), (1, 2, 4), (1, 4, 2), (2, 1, 4), (2, 4, 1), (4, 1, 2), (4, 2, 1), (1, 3,
    3), (3, 1, 3), (3, 3, 1), (2, 2, 3), (2, 3, 2), (3, 2, 2)] else []) else (if Nat.ble (s + 1) 9
    then (if Nat.beq s 8 then [(0, 0, 8), (0, 8, 0), (8, 0, 0), (0, 1, 7), (0, 7, 1), (1, 0, 7),
    (1, 7, 0), (7, 0, 1), (7, 1, 0), (0, 2, 6), (0, 6, 2), (2, 0, 6), (2, 6, 0), (6, 0, 2), (6, 2,
    0), (0, 3, 5), (0, 5, 3), (3, 0, 5), (3, 5, 0), (5, 0, 3), (5, 3, 0), (0, 4, 4), (4, 0, 4),
    (4, 4, 0), (1, 1, 6), (1, 6, 1), (6, 1, 1), (1, 2, 5), (1, 5, 2), (2, 1, 5), (2, 5, 1), (5, 1,
    2), (5, 2, 1), (1, 3, 4), (1, 4, 3), (3, 1, 4), (3, 4, 1), (4, 1, 3), (4, 3, 1), (2, 2, 4),
    (2, 4, 2), (4, 2, 2), (2, 3, 3), (3, 2, 3), (3, 3, 2)] else []) else (if Nat.beq s 9 then [(0,
    0, 9), (0, 9, 0), (9, 0, 0), (0, 1, 8), (0, 8, 1), (1, 0, 8), (1, 8, 0), (8, 0, 1), (8, 1, 0),
    (0, 2, 7), (0, 7, 2), (2, 0, 7), (2, 7, 0), (7, 0, 2), (7, 2, 0), (0, 3, 6), (0, 6, 3), (3, 0,
    6), (3, 6, 0), (6, 0, 3), (6, 3, 0), (0, 4, 5), (0, 5, 4), (4, 0, 5), (4, 5, 0), (5, 0, 4),
    (5, 4, 0), (1, 1, 7), (1, 7, 1), (7, 1, 1), (1, 2, 6), (1, 6, 2), (2, 1, 6), (2, 6, 1), (6, 1,
    2), (6, 2, 1), (1, 3, 5), (1, 5, 3), (3, 1, 5), (3, 5, 1), (5, 1, 3), (5, 3, 1), (1, 4, 4),
    (4, 1, 4), (4, 4, 1), (2, 2, 5), (2, 5, 2), (5, 2, 2), (2, 3, 4), (2, 4, 3), (3, 2, 4), (3, 4,
    2), (4, 2, 3), (4, 3, 2), (3, 3, 3)] else []))))) else (if Nat.ble (s + 1) 15 then (if Nat.ble
    (s + 1) 12 then (if Nat.ble (s + 1) 11 then (if Nat.beq s 10 then [(0, 1, 9), (0, 9, 1), (1,
    0, 9), (1, 9, 0), (9, 0, 1), (9, 1, 0), (0, 2, 8), (0, 8, 2), (2, 0, 8), (2, 8, 0), (8, 0, 2),
    (8, 2, 0), (0, 3, 7), (0, 7, 3), (3, 0, 7), (3, 7, 0), (7, 0, 3), (7, 3, 0), (0, 4, 6), (0, 6,
    4), (4, 0, 6), (4, 6, 0), (6, 0, 4), (6, 4, 0), (0, 5, 5), (5, 0, 5), (5, 5, 0), (1, 1, 8),
    (1, 8, 1), (8, 1, 1), (1, 2, 7), (1, 7, 2), (2, 1, 7), (2, 7, 1), (7, 1, 2), (7, 2, 1), (1, 3,
    6), (1, 6, 3), (3, 1, 6), (3, 6, 1), (6, 1, 3), (6, 3, 1), (1, 4, 5), (1, 5, 4), (4, 1, 5),
    (4, 5, 1), (5, 1, 4), (5, 4, 1), (2, 2, 6), (2, 6, 2), (6, 2, 2), (2, 3, 5), (2, 5, 3), (3, 2,
    5), (3, 5, 2), (5, 2, 3), (5, 3, 2), (2, 4, 4), (4, 2, 4), (4, 4, 2), (3, 3, 4), (3, 4, 3),
    (4, 3, 3)] else []) else (if Nat.beq s 11 then [(0, 2, 9), (0, 9, 2), (2, 0, 9), (2, 9, 0),
    (9, 0, 2), (9, 2, 0), (0, 3, 8), (0, 8, 3), (3, 0, 8), (3, 8, 0), (8, 0, 3), (8, 3, 0), (0, 4,
    7), (0, 7, 4), (4, 0, 7), (4, 7, 0), (7, 0, 4), (7, 4, 0), (0, 5, 6), (0, 6, 5), (5, 0, 6),
    (5, 6, 0), (6, 0, 5), (6, 5, 0), (1, 1, 9), (1, 9, 1), (9, 1, 1), (1, 2, 8), (1, 8, 2), (2, 1,
    8), (2, 8, 1), (8, 1, 2), (8, 2, 1), (1, 3, 7), (1, 7, 3), (3, 1, 7), (3, 7, 1), (7, 1, 3),
    (7, 3, 1), (1, 4, 6), (1, 6, 4), (4, 1, 6), (4, 6, 1), (6, 1, 4), (6, 4, 1), (1, 5, 5), (5, 1,
    5), (5, 5, 1), (2, 2, 7), (2, 7, 2), (7, 2, 2), (2, 3, 6), (2, 6, 3), (3, 2, 6), (3, 6, 2),
    (6, 2, 3), (6, 3, 2), (2, 4, 5), (2, 5, 4), (4, 2, 5), (4, 5, 2), (5, 2, 4), (5, 4, 2), (3, 3,
    5), (3, 5, 3), (5, 3, 3), (3, 4, 4), (4, 3, 4), (4, 4, 3)] else [])) else (if Nat.ble (s + 1)
    13 then (if Nat.beq s 12 then [(0, 3, 9), (0, 9, 3), (3, 0, 9), (3, 9, 0), (9, 0, 3), (9, 3,
    0), (0, 4, 8), (0, 8, 4), (4, 0, 8), (4, 8, 0), (8, 0, 4), (8, 4, 0), (0, 5, 7), (0, 7, 5),
    (5, 0, 7), (5, 7, 0), (7, 0, 5), (7, 5, 0), (0, 6, 6), (6, 0, 6), (6, 6, 0), (1, 2, 9), (1, 9,
    2), (2, 1, 9), (2, 9, 1), (9, 1, 2), (9, 2, 1), (1, 3, 8), (1, 8, 3), (3, 1, 8), (3, 8, 1),
    (8, 1, 3), (8, 3, 1), (1, 4, 7), (1, 7, 4), (4, 1, 7), (4, 7, 1), (7, 1, 4), (7, 4, 1), (1, 5,
    6), (1, 6, 5), (5, 1, 6), (5, 6, 1), (6, 1, 5), (6, 5, 1), (2, 2, 8), (2, 8, 2), (8, 2, 2),
    (2, 3, 7), (2, 7, 3), (3, 2, 7), (3, 7, 2), (7, 2, 3), (7, 3, 2), (2, 4, 6), (2, 6, 4), (4, 2,
    6), (4, 6, 2), (6, 2, 4), (6, 4, 2), (2, 5, 5), (5, 2, 5), (5, 5, 2), (3, 3, 6), (3, 6, 3),
    (6, 3, 3), (3, 4, 5), (3, 5, 4), (4, 3, 5), (4, 5, 3), (5, 3, 4), (5, 4, 3), (4, 4, 4)] else
    []) else (if Nat.ble (s + 1) 14 then (if Nat.beq s 13 then [(0, 4, 9), (0, 9, 4), (4, 0, 9),
    (4, 9, 0), (9, 0, 4), (9, 4, 0), (0, 5, 8), (0, 8, 5), (5, 0, 8), (5, 8, 0), (8, 0, 5), (8, 5,
    0), (0, 6, 7), (0, 7, 6), (6, 0, 7), (6, 7, 0), (7, 0, 6), (7, 6, 0), (1, 3, 9), (1, 9, 3),
    (3, 1, 9), (3, 9, 1), (9, 1, 3), (9, 3, 1), (1, 4, 8), (1, 8, 4), (4, 1, 8), (4, 8, 1), (8, 1,
    4), (8, 4, 1), (1, 5, 7), (1, 7, 5), (5, 1, 7), (5, 7, 1), (7, 1, 5), (7, 5, 1), (1, 6, 6),
    (6, 1, 6), (6, 6, 1), (2, 2, 9), (2, 9, 2), (9, 2, 2), (2, 3, 8), (2, 8, 3), (3, 2, 8), (3, 8,
    2), (8, 2, 3), (8, 3, 2), (2, 4, 7), (2, 7, 4), (4, 2, 7), (4, 7, 2), (7, 2, 4), (7, 4, 2),
    (2, 5, 6), (2, 6, 5), (5, 2, 6), (5, 6, 2), (6, 2, 5), (6, 5, 2), (3, 3, 7), (3, 7, 3), (7, 3,
    3), (3, 4, 6), (3, 6, 4), (4, 3, 6), (4, 6, 3), (6, 3, 4), (6, 4, 3), (3, 5, 5), (5, 3, 5),
    (5, 5, 3), (4, 4, 5), (4, 5, 4), (5, 4, 4)] else []) else (if Nat.beq s 14 then [(0, 5, 9),
    (0, 9, 5), (5, 0, 9), (5, 9, 0), (9, 0, 5), (9, 5, 0), (0, 6, 8), (0, 8, 6), (6, 0, 8), (6, 8,
    0), (8, 0, 6), (8, 6, 0), (0, 7, 7), (7, 0, 7), (7, 7, 0), (1, 4, 9), (1, 9, 4), (4, 1, 9),
    (4, 9, 1), (9, 1, 4), (9, 4, 1), (1, 5, 8), (1, 8, 5), (5, 1, 8), (5, 8, 1), (8, 1, 5), (8, 5,
    1), (1, 6, 7), (1, 7, 6), (6, 1, 7), (6, 7, 1), (7, 1, 6), (7, 6, 1), (2, 3, 9), (2, 9, 3),
    (3, 2, 9), (3, 9, 2), (9, 2, 3), (9, 3, 2), (2, 4, 8), (2, 8, 4), (4, 2, 8), (4, 8, 2), (8, 2,
    4), (8, 4, 2), (2, 5, 7), (2, 7, 5), (5, 2, 7), (5, 7, 2), (7, 2, 5), (7, 5, 2), (2, 6, 6),
    (6, 2, 6), (6, 6, 2), (3, 3, 8), (3, 8, 3), (8, 3, 3), (3, 4, 7), (3, 7, 4), (4, 3, 7), (4, 7,
    3), (7, 3, 4), (7, 4, 3), (3, 5, 6), (3, 6, 5), (5, 3, 6), (5, 6, 3), (6, 3, 5), (6, 5, 3),
    (4, 4, 6), (4, 6, 4), (6, 4, 4), (4, 5, 5), (5, 4, 5), (5, 5, 4)] else [])))) else (if Nat.ble
    (s + 1) 18 then (if Nat.ble (s + 1) 16 then (if Nat.beq s 15 then [(0, 6, 9), (0, 9, 6), (6,
    0, 9), (6, 9, 0), (9, 0, 6), (9, 6, 0), (0, 7, 8), (0, 8, 7), (7, 0, 8), (7, 8, 0), (8, 0, 7),
    (8, 7, 0), (1, 5, 9), (1, 9, 5), (5, 1, 9), (5, 9, 1), (9, 1, 5), (9, 5, 1), (1, 6, 8), (1, 8,
    6), (6, 1, 8), (6, 8, 1), (8, 1, 6), (8, 6, 1), (1, 7, 7), (7, 1, 7), (7, 7, 1), (2, 4, 9),
    (2, 9, 4), (4, 2, 9), (4, 9, 2), (9, 2, 4), (9, 4, 2), (2, 5, 8), (2, 8, 5), (5, 2, 8), (5, 8,
    2), (8, 2, 5), (8, 5, 2), (2, 6, 7), (2, 7, 6), (6, 2, 7), (6, 7, 2), (7, 2, 6), (7, 6, 2),
    (3, 3, 9), (3, 9, 3), (9, 3, 3), (3, 4, 8), (3, 8, 4), (4, 3, 8), (4, 8, 3), (8, 3, 4), (8, 4,
    3), (3, 5, 7), (3, 7, 5), (5, 3, 7), (5, 7, 3), (7, 3, 5), (7, 5, 3), (3, 6, 6), (6, 3, 6),
    (6, 6, 3), (4, 4, 7), (4, 7, 4), (7, 4, 4), (4, 5, 6), (4, 6, 5), (5, 4, 6), (5, 6, 4), (6, 4,
    5), (6, 5, 4), (5, 5, 5)] else []) else (if Nat.ble (s + 1) 17 then (if Nat.beq s 16 then [(0,
    7, 9), (0, 9, 7), (7, 0, 9), (7, 9, 0), (9, 0, 7), (9, 7, 0), (0, 8, 8), (8, 0, 8), (8, 8, 0),
    (1, 6, 9), (1, 9, 6), (6, 1, 9), (6, 9, 1), (9, 1, 6), (9, 6, 1), (1, 7, 8), (1, 8, 7), (7, 1,
    8), (7, 8, 1), (8, 1, 7), (8, 7, 1), (2, 5, 9), (2, 9, 5), (5, 2, 9), (5, 9, 2), (9, 2, 5),
    (9, 5, 2), (2, 6, 8), (2, 8, 6), (6, 2, 8), (6, 8, 2), (8, 2, 6), (8, 6, 2), (2, 7, 7), (7, 2,
    7), (7, 7, 2), (3, 4, 9), (3, 9, 4), (4, 3, 9), (4, 9, 3), (9, 3, 4), (9, 4, 3), (3, 5, 8),
    (3, 8, 5), (5, 3, 8), (5, 8, 3), (8, 3, 5), (8, 5, 3), (3, 6, 7), (3, 7, 6), (6, 3, 7), (6, 7,
    3), (7, 3, 6), (7, 6, 3), (4, 4, 8), (4, 8, 4), (8, 4, 4), (4, 5, 7), (4, 7, 5), (5, 4, 7),
    (5, 7, 4), (7, 4, 5), (7, 5, 4), (4, 6, 6), (6, 4, 6), (6, 6, 4), (5, 5, 6), (5, 6, 5), (6, 5,
    5)] else []) else (if Nat.beq s 17 then [(0, 8, 9), (0, 9, 8), (8, 0, 9), (8, 9, 0), (9, 0,
    8), (9, 8, 0), (1, 7, 9), (1, 9, 7), (7, 1, 9), (7, 9, 1), (9, 1, 7), (9, 7, 1), (1, 8, 8),
    (8, 1, 8), (8, 8, 1), (2, 6, 9), (2, 9, 6), (6, 2, 9), (6, 9, 2), (9, 2, 6), (9, 6, 2), (2, 7,
    8), (2, 8, 7), (7, 2, 8), (7, 8, 2), (8, 2, 7), (8, 7, 2), (3, 5, 9), (3, 9, 5), (5, 3, 9),
    (5, 9, 3), (9, 3, 5), (9, 5, 3), (3, 6, 8), (3, 8, 6), (6, 3, 8), (6, 8, 3), (8, 3, 6), (8, 6,
    3), (3, 7, 7), (7, 3, 7), (7, 7, 3), (4, 4, 9), (4, 9, 4), (9, 4, 4), (4, 5, 8), (4, 8, 5),
    (5, 4, 8), (5, 8, 4), (8, 4, 5), (8, 5, 4), (4, 6, 7), (4, 7, 6), (6, 4, 7), (6, 7, 4), (7, 4,
    6), (7, 6, 4), (5, 5, 7), (5, 7, 5), (7, 5, 5), (5, 6, 6), (6, 5, 6), (6, 6, 5)] else [])))
    else (if Nat.ble (s + 1) 19 then (if Nat.beq s 18 then [(0, 9, 9), (9, 0, 9), (9, 9, 0), (1,
    8, 9), (1, 9, 8), (8, 1, 9), (8, 9, 1), (9, 1, 8), (9, 8, 1), (2, 7, 9), (2, 9, 7), (7, 2, 9),
    (7, 9, 2), (9, 2, 7), (9, 7, 2), (2, 8, 8), (8, 2, 8), (8, 8, 2), (3, 6, 9), (3, 9, 6), (6, 3,
    9), (6, 9, 3), (9, 3, 6), (9, 6, 3), (3, 7, 8), (3, 8, 7), (7, 3, 8), (7, 8, 3), (8, 3, 7),
    (8, 7, 3), (4, 5, 9), (4, 9, 5), (5, 4, 9), (5, 9, 4), (9, 4, 5), (9, 5, 4), (4, 6, 8), (4, 8,
    6), (6, 4, 8), (6, 8, 4), (8, 4, 6), (8, 6, 4), (4, 7, 7), (7, 4, 7), (7, 7, 4), (5, 5, 8),
    (5, 8, 5), (8, 5, 5), (5, 6, 7), (5, 7, 6), (6, 5, 7), (6, 7, 5), (7, 5, 6), (7, 6, 5), (6, 6,
    6)] else []) else (if Nat.ble (s + 1) 20 then (if Nat.beq s 19 then [(1, 9, 9), (9, 1, 9), (9,
    9, 1), (2, 8, 9), (2, 9, 8), (8, 2, 9), (8, 9, 2), (9, 2, 8), (9, 8, 2), (5, 6, 8), (5, 8, 6),
    (6, 5, 8), (6, 8, 5), (8, 5, 6), (8, 6, 5), (6, 6, 7), (6, 7, 6), (7, 6, 6)] else []) else (if
    Nat.beq s 20 then [(2, 9, 9), (9, 2, 9), (9, 9, 2), (6, 6, 8), (6, 8, 6), (8, 6, 6)] else
    []))))))

private def cert5_46_wCnt (t : ℕ × ℕ × ℕ) : ℤ :=
  if Nat.beq (t.1 + t.2.1 + t.2.2) 46 then (let k := t.1 * 21 + t.2.1; (if Nat.ble (k + 1) 266
    then (if Nat.ble (k + 1) 226 then (if Nat.ble (k + 1) 187 then (if Nat.ble (k + 1) 166 then
    (if Nat.beq k 146 then (Int.negSucc 999) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 186 then
    (if Nat.beq k 166 then (Int.negSucc 999) else (Int.ofNat 0)) else (if Nat.beq k 186 then
    (Int.negSucc 999) else (Int.ofNat 0)))) else (if Nat.ble (k + 1) 206 then (if Nat.beq k 187
    then (Int.negSucc 999) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 207 then (if Nat.beq k 206
    then (Int.ofNat 1000) else (Int.ofNat 0)) else (if Nat.beq k 207 then (Int.ofNat 1000) else
    (Int.ofNat 0))))) else (if Nat.ble (k + 1) 246 then (if Nat.ble (k + 1) 227 then (if Nat.beq k
    226 then (Int.negSucc 999) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 228 then (if Nat.beq k
    227 then (Int.ofNat 1000) else (Int.ofNat 0)) else (if Nat.beq k 228 then (Int.ofNat 1000)
    else (Int.ofNat 0)))) else (if Nat.ble (k + 1) 247 then (if Nat.beq k 246 then (Int.ofNat
    1000) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 248 then (if Nat.beq k 247 then (Int.ofNat
    1000) else (Int.ofNat 0)) else (if Nat.beq k 248 then (Int.negSucc 999) else (Int.ofNat
    0)))))) else (if Nat.ble (k + 1) 288 then (if Nat.ble (k + 1) 269 then (if Nat.ble (k + 1) 267
    then (if Nat.beq k 266 then (Int.negSucc 999) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 268
    then (if Nat.beq k 267 then (Int.ofNat 1000) else (Int.ofNat 0)) else (if Nat.beq k 268 then
    (Int.negSucc 999) else (Int.ofNat 0)))) else (if Nat.ble (k + 1) 286 then (if Nat.beq k 269
    then (Int.negSucc 999) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 287 then (if Nat.beq k 286
    then (Int.ofNat 1000) else (Int.ofNat 0)) else (if Nat.beq k 287 then (Int.negSucc 999) else
    (Int.ofNat 0))))) else (if Nat.ble (k + 1) 309 then (if Nat.ble (k + 1) 289 then (if Nat.beq k
    288 then (Int.ofNat 1000) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 308 then (if Nat.beq k
    289 then (Int.ofNat 1000) else (Int.ofNat 0)) else (if Nat.beq k 308 then (Int.negSucc 999)
    else (Int.ofNat 0)))) else (if Nat.ble (k + 1) 310 then (if Nat.beq k 309 then (Int.ofNat
    1000) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 330 then (if Nat.beq k 310 then
    (Int.negSucc 999) else (Int.ofNat 0)) else (if Nat.beq k 330 then (Int.negSucc 999) else
    (Int.ofNat 0)))))))) else (Int.ofNat 0)

private def cert5_46_wPC (t : ℕ × ℕ × ℕ) : ℤ :=
  if Nat.beq (t.1 + t.2.1 + t.2.2) 46 then (let k := t.1 * 21 + t.2.1; (if Nat.ble (k + 1) 266
    then (if Nat.ble (k + 1) 226 then (if Nat.ble (k + 1) 187 then (if Nat.ble (k + 1) 166 then
    (if Nat.beq k 146 then (Int.ofNat 622) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 186 then
    (if Nat.beq k 166 then (Int.ofNat 552) else (Int.ofNat 0)) else (if Nat.beq k 186 then
    (Int.ofNat 251) else (Int.ofNat 0)))) else (if Nat.ble (k + 1) 206 then (if Nat.beq k 187 then
    (Int.ofNat 357) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 207 then (if Nat.beq k 206 then
    (Int.negSucc 100) else (Int.ofNat 0)) else (if Nat.beq k 207 then (Int.negSucc 82) else
    (Int.ofNat 0))))) else (if Nat.ble (k + 1) 246 then (if Nat.ble (k + 1) 227 then (if Nat.beq k
    226 then (Int.negSucc 84) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 228 then (if Nat.beq k
    227 then (Int.ofNat 11) else (Int.ofNat 0)) else (if Nat.beq k 228 then (Int.negSucc 87) else
    (Int.ofNat 0)))) else (if Nat.ble (k + 1) 247 then (if Nat.beq k 246 then (Int.ofNat 160) else
    (Int.ofNat 0)) else (if Nat.ble (k + 1) 248 then (if Nat.beq k 247 then (Int.ofNat 143) else
    (Int.ofNat 0)) else (if Nat.beq k 248 then (Int.negSucc 78) else (Int.ofNat 0)))))) else (if
    Nat.ble (k + 1) 288 then (if Nat.ble (k + 1) 269 then (if Nat.ble (k + 1) 267 then (if Nat.beq
    k 266 then (Int.negSucc 93) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 268 then (if Nat.beq
    k 267 then (Int.ofNat 139) else (Int.ofNat 0)) else (if Nat.beq k 268 then (Int.negSucc 43)
    else (Int.ofNat 0)))) else (if Nat.ble (k + 1) 286 then (if Nat.beq k 269 then (Int.negSucc
    81) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 287 then (if Nat.beq k 286 then (Int.negSucc
    109) else (Int.ofNat 0)) else (if Nat.beq k 287 then (Int.ofNat 285) else (Int.ofNat 0)))))
    else (if Nat.ble (k + 1) 309 then (if Nat.ble (k + 1) 289 then (if Nat.beq k 288 then
    (Int.negSucc 82) else (Int.ofNat 0)) else (if Nat.ble (k + 1) 308 then (if Nat.beq k 289 then
    (Int.negSucc 79) else (Int.ofNat 0)) else (if Nat.beq k 308 then (Int.ofNat 106) else
    (Int.ofNat 0)))) else (if Nat.ble (k + 1) 310 then (if Nat.beq k 309 then (Int.ofNat 12) else
    (Int.ofNat 0)) else (if Nat.ble (k + 1) 330 then (if Nat.beq k 310 then (Int.ofNat 30) else
    (Int.ofNat 0)) else (if Nat.beq k 330 then (Int.ofNat 45) else (Int.ofNat 0)))))))) else
    (Int.ofNat 0)

private def cert5_46_wQ (t : ℕ × ℕ × ℕ) (r : ℕ) : ℤ :=
  if Nat.beq (t.1 + t.2.1 + t.2.2) 46 && Nat.ble r 20 then (let k := (t.1 * 21 + t.2.1) * 21 + r;
    (if Nat.ble (k + 1) 5226 then (if Nat.ble (k + 1) 4756 then (if Nat.ble (k + 1) 3935 then (if
    Nat.ble (k + 1) 3506 then (if Nat.ble (k + 1) 3493 then (if Nat.ble (k + 1) 3086 then (if
    Nat.beq k 3072 then (Int.negSucc 999) else (Int.ofNat 0)) else (if Nat.beq k 3086 then
    (Int.negSucc 999) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 3505 then (if Nat.beq k 3493
    then (Int.negSucc 999) else (Int.ofNat 0)) else (if Nat.beq k 3505 then (Int.negSucc 999) else
    (Int.ofNat 0)))) else (if Nat.ble (k + 1) 3924 then (if Nat.ble (k + 1) 3914 then (if Nat.beq
    k 3506 then (Int.negSucc 999) else (Int.ofNat 0)) else (if Nat.beq k 3914 then (Int.negSucc
    999) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 3926 then (if Nat.beq k 3924 then
    (Int.ofNat 1000) else (Int.ofNat 0)) else (if Nat.beq k 3926 then (Int.negSucc 999) else
    (Int.ofNat 0))))) else (if Nat.ble (k + 1) 4346 then (if Nat.ble (k + 1) 4335 then (if Nat.ble
    (k + 1) 3946 then (if Nat.beq k 3935 then (Int.negSucc 999) else (Int.ofNat 0)) else (if
    Nat.beq k 3946 then (Int.negSucc 538) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 4343 then
    (if Nat.beq k 4335 then (Int.ofNat 1000) else (Int.ofNat 0)) else (if Nat.beq k 4343 then
    (Int.ofNat 1000) else (Int.ofNat 0)))) else (if Nat.ble (k + 1) 4365 then (if Nat.ble (k + 1)
    4356 then (if Nat.beq k 4346 then (Int.ofNat 1000) else (Int.ofNat 0)) else (if Nat.beq k 4356
    then (Int.ofNat 1000) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 4366 then (if Nat.beq k
    4365 then (Int.ofNat 1000) else (Int.ofNat 0)) else (if Nat.beq k 4366 then (Int.ofNat 1000)
    else (Int.ofNat 0)))))) else (if Nat.ble (k + 1) 5177 then (if Nat.ble (k + 1) 4784 then (if
    Nat.ble (k + 1) 4766 then (if Nat.ble (k + 1) 4762 then (if Nat.beq k 4756 then (Int.ofNat
    1000) else (Int.ofNat 0)) else (if Nat.beq k 4762 then (Int.ofNat 1000) else (Int.ofNat 0)))
    else (if Nat.ble (k + 1) 4777 then (if Nat.beq k 4766 then (Int.ofNat 1000) else (Int.ofNat
    0)) else (if Nat.beq k 4777 then (Int.ofNat 1000) else (Int.ofNat 0)))) else (if Nat.ble (k +
    1) 4798 then (if Nat.ble (k + 1) 4786 then (if Nat.beq k 4784 then (Int.ofNat 1000) else
    (Int.ofNat 0)) else (if Nat.beq k 4786 then (Int.ofNat 68) else (Int.ofNat 0))) else (if
    Nat.ble (k + 1) 4806 then (if Nat.beq k 4798 then (Int.ofNat 1000) else (Int.ofNat 0)) else
    (if Nat.beq k 4806 then (Int.ofNat 1000) else (Int.ofNat 0))))) else (if Nat.ble (k + 1) 5203
    then (if Nat.ble (k + 1) 5186 then (if Nat.ble (k + 1) 5181 then (if Nat.beq k 5177 then
    (Int.ofNat 1000) else (Int.ofNat 0)) else (if Nat.beq k 5181 then (Int.ofNat 1000) else
    (Int.ofNat 0))) else (if Nat.ble (k + 1) 5198 then (if Nat.beq k 5186 then (Int.negSucc 999)
    else (Int.ofNat 0)) else (if Nat.beq k 5198 then (Int.ofNat 1000) else (Int.ofNat 0)))) else
    (if Nat.ble (k + 1) 5219 then (if Nat.ble (k + 1) 5206 then (if Nat.beq k 5203 then (Int.ofNat
    1000) else (Int.ofNat 0)) else (if Nat.beq k 5206 then (Int.negSucc 999) else (Int.ofNat 0)))
    else (if Nat.ble (k + 1) 5225 then (if Nat.beq k 5219 then (Int.ofNat 1000) else (Int.ofNat
    0)) else (if Nat.beq k 5225 then (Int.ofNat 1000) else (Int.ofNat 0))))))) else (if Nat.ble (k
    + 1) 6046 then (if Nat.ble (k + 1) 5644 then (if Nat.ble (k + 1) 5619 then (if Nat.ble (k + 1)
    5600 then (if Nat.ble (k + 1) 5598 then (if Nat.beq k 5226 then (Int.ofNat 1000) else
    (Int.ofNat 0)) else (if Nat.beq k 5598 then (Int.ofNat 1000) else (Int.ofNat 0))) else (if
    Nat.ble (k + 1) 5606 then (if Nat.beq k 5600 then (Int.ofNat 1000) else (Int.ofNat 0)) else
    (if Nat.beq k 5606 then (Int.ofNat 1000) else (Int.ofNat 0)))) else (if Nat.ble (k + 1) 5626
    then (if Nat.ble (k + 1) 5622 then (if Nat.beq k 5619 then (Int.ofNat 1000) else (Int.ofNat
    0)) else (if Nat.beq k 5622 then (Int.ofNat 1000) else (Int.ofNat 0))) else (if Nat.ble (k +
    1) 5640 then (if Nat.beq k 5626 then (Int.negSucc 999) else (Int.ofNat 0)) else (if Nat.beq k
    5640 then (Int.ofNat 1000) else (Int.ofNat 0))))) else (if Nat.ble (k + 1) 6019 then (if
    Nat.ble (k + 1) 5661 then (if Nat.ble (k + 1) 5646 then (if Nat.beq k 5644 then (Int.ofNat
    1000) else (Int.ofNat 0)) else (if Nat.beq k 5646 then (Int.ofNat 592) else (Int.ofNat 0)))
    else (if Nat.ble (k + 1) 5666 then (if Nat.beq k 5661 then (Int.ofNat 1000) else (Int.ofNat
    0)) else (if Nat.beq k 5666 then (Int.ofNat 1000) else (Int.ofNat 0)))) else (if Nat.ble (k +
    1) 6040 then (if Nat.ble (k + 1) 6026 then (if Nat.beq k 6019 then (Int.ofNat 1000) else
    (Int.ofNat 0)) else (if Nat.beq k 6026 then (Int.ofNat 1000) else (Int.ofNat 0))) else (if
    Nat.ble (k + 1) 6041 then (if Nat.beq k 6040 then (Int.negSucc 999) else (Int.ofNat 0)) else
    (if Nat.beq k 6041 then (Int.ofNat 572) else (Int.ofNat 0)))))) else (if Nat.ble (k + 1) 6486
    then (if Nat.ble (k + 1) 6082 then (if Nat.ble (k + 1) 6063 then (if Nat.ble (k + 1) 6061 then
    (if Nat.beq k 6046 then (Int.negSucc 999) else (Int.ofNat 0)) else (if Nat.beq k 6061 then
    (Int.ofNat 1000) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 6066 then (if Nat.beq k 6063
    then (Int.ofNat 1000) else (Int.ofNat 0)) else (if Nat.beq k 6066 then (Int.ofNat 1000) else
    (Int.ofNat 0)))) else (if Nat.ble (k + 1) 6086 then (if Nat.ble (k + 1) 6085 then (if Nat.beq
    k 6082 then (Int.ofNat 1000) else (Int.ofNat 0)) else (if Nat.beq k 6085 then (Int.ofNat 1000)
    else (Int.ofNat 0))) else (if Nat.ble (k + 1) 6482 then (if Nat.beq k 6086 then (Int.ofNat
    1000) else (Int.ofNat 0)) else (if Nat.beq k 6482 then (Int.ofNat 1000) else (Int.ofNat 0)))))
    else (if Nat.ble (k + 1) 6524 then (if Nat.ble (k + 1) 6504 then (if Nat.ble (k + 1) 6503 then
    (if Nat.beq k 6486 then (Int.negSucc 999) else (Int.ofNat 0)) else (if Nat.beq k 6503 then
    (Int.ofNat 1000) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 6506 then (if Nat.beq k 6504
    then (Int.ofNat 1000) else (Int.ofNat 0)) else (if Nat.beq k 6506 then (Int.negSucc 92) else
    (Int.ofNat 0)))) else (if Nat.ble (k + 1) 6945 then (if Nat.ble (k + 1) 6526 then (if Nat.beq
    k 6524 then (Int.ofNat 586) else (Int.ofNat 0)) else (if Nat.beq k 6526 then (Int.ofNat 447)
    else (Int.ofNat 0))) else (if Nat.ble (k + 1) 6946 then (if Nat.beq k 6945 then (Int.ofNat
    539) else (Int.ofNat 0)) else (if Nat.beq k 6946 then (Int.ofNat 229) else (Int.ofNat
    0))))))))) else (Int.ofNat 0)

private def cert5_46_wC (t : ℕ × ℕ × ℕ) (r : ℕ) : ℤ :=
  if Nat.beq (t.1 + t.2.1 + t.2.2) 46 && Nat.ble r 20 then (let k := (t.1 * 21 + t.2.1) * 21 + r;
    (if Nat.ble (k + 1) 5226 then (if Nat.ble (k + 1) 4756 then (if Nat.ble (k + 1) 3935 then (if
    Nat.ble (k + 1) 3506 then (if Nat.ble (k + 1) 3493 then (if Nat.ble (k + 1) 3086 then (if
    Nat.beq k 3072 then (Int.negSucc 999) else (Int.ofNat 0)) else (if Nat.beq k 3086 then
    (Int.ofNat 75) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 3505 then (if Nat.beq k 3493 then
    (Int.negSucc 347) else (Int.ofNat 0)) else (if Nat.beq k 3505 then (Int.ofNat 102) else
    (Int.ofNat 0)))) else (if Nat.ble (k + 1) 3924 then (if Nat.ble (k + 1) 3914 then (if Nat.beq
    k 3506 then (Int.ofNat 108) else (Int.ofNat 0)) else (if Nat.beq k 3914 then (Int.ofNat 170)
    else (Int.ofNat 0))) else (if Nat.ble (k + 1) 3926 then (if Nat.beq k 3924 then (Int.ofNat
    136) else (Int.ofNat 0)) else (if Nat.beq k 3926 then (Int.ofNat 123) else (Int.ofNat 0)))))
    else (if Nat.ble (k + 1) 4346 then (if Nat.ble (k + 1) 4335 then (if Nat.ble (k + 1) 3946 then
    (if Nat.beq k 3935 then (Int.negSucc 141) else (Int.ofNat 0)) else (if Nat.beq k 3946 then
    (Int.ofNat 74) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 4343 then (if Nat.beq k 4335 then
    (Int.ofNat 132) else (Int.ofNat 0)) else (if Nat.beq k 4343 then (Int.ofNat 103) else
    (Int.ofNat 0)))) else (if Nat.ble (k + 1) 4365 then (if Nat.ble (k + 1) 4356 then (if Nat.beq
    k 4346 then (Int.ofNat 164) else (Int.ofNat 0)) else (if Nat.beq k 4356 then (Int.ofNat 271)
    else (Int.ofNat 0))) else (if Nat.ble (k + 1) 4366 then (if Nat.beq k 4365 then (Int.ofNat
    196) else (Int.ofNat 0)) else (if Nat.beq k 4366 then (Int.ofNat 228) else (Int.ofNat 0))))))
    else (if Nat.ble (k + 1) 5177 then (if Nat.ble (k + 1) 4784 then (if Nat.ble (k + 1) 4766 then
    (if Nat.ble (k + 1) 4762 then (if Nat.beq k 4756 then (Int.ofNat 121) else (Int.ofNat 0)) else
    (if Nat.beq k 4762 then (Int.ofNat 4) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 4777 then
    (if Nat.beq k 4766 then (Int.ofNat 256) else (Int.ofNat 0)) else (if Nat.beq k 4777 then
    (Int.ofNat 22) else (Int.ofNat 0)))) else (if Nat.ble (k + 1) 4798 then (if Nat.ble (k + 1)
    4786 then (if Nat.beq k 4784 then (Int.ofNat 77) else (Int.ofNat 0)) else (if Nat.beq k 4786
    then (Int.ofNat 100) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 4806 then (if Nat.beq k
    4798 then (Int.ofNat 114) else (Int.ofNat 0)) else (if Nat.beq k 4806 then (Int.ofNat 167)
    else (Int.ofNat 0))))) else (if Nat.ble (k + 1) 5203 then (if Nat.ble (k + 1) 5186 then (if
    Nat.ble (k + 1) 5181 then (if Nat.beq k 5177 then (Int.ofNat 7) else (Int.ofNat 0)) else (if
    Nat.beq k 5181 then (Int.negSucc 49) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 5198 then
    (if Nat.beq k 5186 then (Int.ofNat 110) else (Int.ofNat 0)) else (if Nat.beq k 5198 then
    (Int.ofNat 17) else (Int.ofNat 0)))) else (if Nat.ble (k + 1) 5219 then (if Nat.ble (k + 1)
    5206 then (if Nat.beq k 5203 then (Int.ofNat 60) else (Int.ofNat 0)) else (if Nat.beq k 5206
    then (Int.ofNat 165) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 5225 then (if Nat.beq k
    5219 then (Int.ofNat 76) else (Int.ofNat 0)) else (if Nat.beq k 5225 then (Int.ofNat 131) else
    (Int.ofNat 0))))))) else (if Nat.ble (k + 1) 6046 then (if Nat.ble (k + 1) 5644 then (if
    Nat.ble (k + 1) 5619 then (if Nat.ble (k + 1) 5600 then (if Nat.ble (k + 1) 5598 then (if
    Nat.beq k 5226 then (Int.ofNat 228) else (Int.ofNat 0)) else (if Nat.beq k 5598 then
    (Int.negSucc 320) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 5606 then (if Nat.beq k 5600
    then (Int.negSucc 12) else (Int.ofNat 0)) else (if Nat.beq k 5606 then (Int.ofNat 191) else
    (Int.ofNat 0)))) else (if Nat.ble (k + 1) 5626 then (if Nat.ble (k + 1) 5622 then (if Nat.beq
    k 5619 then (Int.negSucc 251) else (Int.ofNat 0)) else (if Nat.beq k 5622 then (Int.ofNat 9)
    else (Int.ofNat 0))) else (if Nat.ble (k + 1) 5640 then (if Nat.beq k 5626 then (Int.ofNat
    171) else (Int.ofNat 0)) else (if Nat.beq k 5640 then (Int.negSucc 16) else (Int.ofNat 0)))))
    else (if Nat.ble (k + 1) 6019 then (if Nat.ble (k + 1) 5661 then (if Nat.ble (k + 1) 5646 then
    (if Nat.beq k 5644 then (Int.ofNat 84) else (Int.ofNat 0)) else (if Nat.beq k 5646 then
    (Int.ofNat 163) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 5666 then (if Nat.beq k 5661
    then (Int.ofNat 23) else (Int.ofNat 0)) else (if Nat.beq k 5666 then (Int.ofNat 154) else
    (Int.ofNat 0)))) else (if Nat.ble (k + 1) 6040 then (if Nat.ble (k + 1) 6026 then (if Nat.beq
    k 6019 then (Int.ofNat 21) else (Int.ofNat 0)) else (if Nat.beq k 6026 then (Int.ofNat 37)
    else (Int.ofNat 0))) else (if Nat.ble (k + 1) 6041 then (if Nat.beq k 6040 then (Int.negSucc
    85) else (Int.ofNat 0)) else (if Nat.beq k 6041 then (Int.negSucc 70) else (Int.ofNat 0))))))
    else (if Nat.ble (k + 1) 6486 then (if Nat.ble (k + 1) 6082 then (if Nat.ble (k + 1) 6063 then
    (if Nat.ble (k + 1) 6061 then (if Nat.beq k 6046 then (Int.ofNat 209) else (Int.ofNat 0)) else
    (if Nat.beq k 6061 then (Int.negSucc 61) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 6066
    then (if Nat.beq k 6063 then (Int.ofNat 52) else (Int.ofNat 0)) else (if Nat.beq k 6066 then
    (Int.ofNat 225) else (Int.ofNat 0)))) else (if Nat.ble (k + 1) 6086 then (if Nat.ble (k + 1)
    6085 then (if Nat.beq k 6082 then (Int.ofNat 63) else (Int.ofNat 0)) else (if Nat.beq k 6085
    then (Int.ofNat 113) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 6482 then (if Nat.beq k
    6086 then (Int.ofNat 195) else (Int.ofNat 0)) else (if Nat.beq k 6482 then (Int.ofNat 39) else
    (Int.ofNat 0))))) else (if Nat.ble (k + 1) 6524 then (if Nat.ble (k + 1) 6504 then (if Nat.ble
    (k + 1) 6503 then (if Nat.beq k 6486 then (Int.ofNat 19) else (Int.ofNat 0)) else (if Nat.beq
    k 6503 then (Int.ofNat 68) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 6506 then (if Nat.beq
    k 6504 then (Int.ofNat 92) else (Int.ofNat 0)) else (if Nat.beq k 6506 then (Int.ofNat 97)
    else (Int.ofNat 0)))) else (if Nat.ble (k + 1) 6945 then (if Nat.ble (k + 1) 6526 then (if
    Nat.beq k 6524 then (Int.ofNat 60) else (Int.ofNat 0)) else (if Nat.beq k 6526 then (Int.ofNat
    96) else (Int.ofNat 0))) else (if Nat.ble (k + 1) 6946 then (if Nat.beq k 6945 then (Int.ofNat
    104) else (Int.ofNat 0)) else (if Nat.beq k 6946 then (Int.ofNat 93) else (Int.ofNat
    0))))))))) else (Int.ofNat 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma cert5_p0 : checkGridsSymClamped 20 9 46 validLine4Clean [(6, 20, 20)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma cert5_p1 : checkGridsSymClamped 20 9 46 validLine4Clean [(7, 19, 20)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma cert5_p2 : checkGridsSymClamped 20 9 46 validLine4Clean [(8, 18, 20)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma cert5_p3 : checkGridsSymClamped 20 9 46 validLine4Clean [(8, 19, 19)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma cert5_p4 : checkGridsSymClamped 20 9 46 validLine4Clean [(9, 17, 20)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma cert5_p5 : checkGridsSymClamped 20 9 46 validLine4Clean [(9, 18, 19)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma cert5_p6 : checkGridsSymClamped 20 9 46 validLine4Clean [(10, 16, 20)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma cert5_p7 : checkGridsSymClamped 20 9 46 validLine4Clean [(10, 17, 19)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma cert5_p8 : checkGridsSymClamped 20 9 46 validLine4Clean [(10, 18, 18)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma cert5_p9 : checkGridsSymClamped 20 9 46 validLine4Clean [(11, 15, 20)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma cert5_p10 : checkGridsSymClamped 20 9 46 validLine4Clean [(11, 16, 19)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma cert5_p11 : checkGridsSymClamped 20 9 46 validLine4Clean [(11, 17, 18)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma cert5_p12 : checkGridsSymClamped 20 9 46 validLine4Clean [(12, 14, 20)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma cert5_p13 : checkGridsSymClamped 20 9 46 validLine4Clean [(12, 15, 19)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma cert5_p14 : checkGridsSymClamped 20 9 46 validLine4Clean [(12, 16, 18)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma cert5_p15 : checkGridsSymClamped 20 9 46 validLine4Clean [(12, 17, 17)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma cert5_p16 : checkGridsSymClamped 20 9 46 validLine4Clean [(13, 13, 20)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma cert5_p17 : checkGridsSymClamped 20 9 46 validLine4Clean [(13, 14, 19)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma cert5_p18 : checkGridsSymClamped 20 9 46 validLine4Clean [(13, 15, 18)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma cert5_p19 : checkGridsSymClamped 20 9 46 validLine4Clean [(13, 16, 17)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma cert5_p20 : checkGridsSymClamped 20 9 46 validLine4Clean [(14, 14, 18)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma cert5_p21 : checkGridsSymClamped 20 9 46 validLine4Clean [(14, 15, 17)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma cert5_p22 : checkGridsSymClamped 20 9 46 validLine4Clean [(14, 16, 16)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma cert5_p23 : checkGridsSymClamped 20 9 46 validLine4Clean [(15, 15, 16)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private lemma cert5_all_pencils :
    checkGridsSymClamped 20 9 46 validLine4Clean (genSortedPencils 20 46) vl4Clean_sortedRows
      vl4Clean_rows
      595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC = true := by
  have hp_eq : genSortedPencils 20 46 = [(6, 20, 20), (7, 19, 20), (8, 18, 20), (8, 19, 19), (9,
    17, 20), (9, 18, 19), (10, 16, 20), (10, 17, 19), (10, 18, 18), (11, 15, 20), (11, 16, 19),
    (11, 17, 18), (12, 14, 20), (12, 15, 19), (12, 16, 18), (12, 17, 17), (13, 13, 20), (13, 14,
    19), (13, 15, 18), (13, 16, 17), (14, 14, 18), (14, 15, 17), (14, 16, 16), (15, 15, 16)] := rfl
  rw [hp_eq]
  exact (checkGrids_cons cert5_p0 (checkGrids_cons cert5_p1 (checkGrids_cons cert5_p2
    (checkGrids_cons cert5_p3 (checkGrids_cons cert5_p4 (checkGrids_cons cert5_p5 (checkGrids_cons
    cert5_p6 (checkGrids_cons cert5_p7 (checkGrids_cons cert5_p8 (checkGrids_cons cert5_p9
    (checkGrids_cons cert5_p10 (checkGrids_cons cert5_p11 (checkGrids_cons cert5_p12
    (checkGrids_cons cert5_p13 (checkGrids_cons cert5_p14 (checkGrids_cons cert5_p15
    (checkGrids_cons cert5_p16 (checkGrids_cons cert5_p17 (checkGrids_cons cert5_p18
    (checkGrids_cons cert5_p19 (checkGrids_cons cert5_p20 (checkGrids_cons cert5_p21
    (checkGrids_cons cert5_p22 (checkGrids_cons cert5_p23 rfl))))))))))))))))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
-- Allow kernel reduction of this part of the finite certificate.
private theorem upperBound_5 : UpperBound 5 45 :=
  codim2_flag_farkas_sym (n := 3) (R₁ := 20) (R₂ := 9) (M := 46) (by decide)
    upperBound_3 upperBound_4 validLine4Clean validLine4Clean_sym validLine4Clean_holds
    validLine4Clean_sum_le (genSortedPencils 20 46) vl4Clean_sortedRows vl4Clean_rows
    mem_genSortedPencils (sortedRows_of_check rfl) (allRows_of_check rfl)
    1000 (-1000) (-138741360) 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC
    rfl cert5_all_pencils (by decide)

end CapSetDimFive

open CapSetDimFive

/-- **Largest cap set in dimension five.** Let $\mathbb{F}_3$ be the field with three elements.
The largest subset of $\mathbb{F}_3^5$ containing no three-term arithmetic progression, that is,
no elements $a, b, c$ of the subset with $a + c = 2b$ and $a \neq b$, has exactly $45$ elements.

Over $\mathbb{F}_3$ these subsets are exactly the caps: sets with no three distinct collinear
points.

Source: Y. Edel, S. Ferret, I. Landjev, and L. Storme, *The classification of
the largest caps in AG(5,3)*, J. Combin. Theory Ser. A 99 (2002), 95–110;
OEIS A090245; listed in SqueezeBench `SqueezeBench/Problems/CapSet/README.md`. -/
public theorem capSet_dim_five :
    addRothNumber (Finset.univ : Finset (Fin 5 → ZMod 3)) = 45 := by
  apply le_antisymm
  · obtain ⟨s, _, hc, hf⟩ := addRothNumber_spec (Finset.univ : Finset (Fin 5 → ZMod 3))
    rw [← hc]
    exact upperBound_5 s ((isCap_iff_threeAPFree s).mpr hf)
  · obtain ⟨s, hf, hc⟩ := lowerBound_5
    exact hc.trans (((isCap_iff_threeAPFree s).mp hf).le_addRothNumber (Finset.subset_univ _))

end MathlibExt.Combinatorics.Additive.ThreeAPFreeValuesWanted
