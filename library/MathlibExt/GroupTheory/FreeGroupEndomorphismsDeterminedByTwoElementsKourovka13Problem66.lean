/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.EndomorphismsDeterminedByTwoElementsKourovka13Problem66
import MathlibExt.GroupTheory.FreeBasisCayleyTree
import MathlibExt.GroupTheory.CayleyGraphTransitivity
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.Group

/-!
# Two words determine endomorphisms with non-cyclic images in a free group of finite rank

The first word controls displacements in the Cayley tree. The second records conjugates of
this word, with the positions encoded by the lengths of the blocks. The four-point inequality
allows the blocks to be read from a common vertex, even for two different evaluations.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 13.66 (V. E.
Shpil'rain). UnsolvedMath record UM-00700984 (`KOU-13.66`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

namespace MathlibExt.GroupTheory.EndomorphismsDeterminedByTwoElementsKourovka13Problem66Wanted

open SimpleGraph
open scoped commutatorElement

noncomputable section

variable {ι : Type}

private abbrev F (ι : Type) := FreeGroup ι
private abbrev tree (ι : Type) := mulCayley (Set.range (FreeGroupBasis.ofFreeGroup ι))

private theorem tree_spec : (tree ι).IsTree := (FreeGroupBasis.ofFreeGroup ι).isTree_mulCayley

private def d (x y : F ι) := (tree ι).dist x y

@[simp] private lemma self (x : F ι) : d x x = 0 := dist_self

private lemma sym (x y : F ι) : d x y = d y x := dist_comm

private lemma zero {x y : F ι} : d x y = 0 ↔ x = y := tree_spec.connected.dist_eq_zero_iff

private lemma tri (x y z : F ι) : d x z ≤ d x y + d y z := tree_spec.connected.dist_triangle

@[simp] private lemma left (g x y : F ι) : d (g * x) (g * y) = d x y :=
  (mulCayleyLeftTranslation (Set.range (FreeGroupBasis.ofFreeGroup ι)) g).dist_eq x y

private lemma step {x y : F ι} (h : 0 < d x y) :
    ∃ s, d x s = 1 ∧ d x y = d s y + 1 := by
  obtain ⟨p, hp⟩ := tree_spec.connected.exists_walk_length_eq_dist x y
  change p.length = d x y at hp
  cases p with
  | nil => simp at hp h
  | @cons _ s _ a p =>
    have hs : d x s = 1 := dist_eq_one_iff_adj.mpr a
    have : d s y ≤ p.length := dist_le p
    rw [Walk.length_cons] at hp
    exact ⟨s, hs, by have := tri x s y; omega⟩

private lemma dichotomy {x s : F ι} (h : d x s = 1) (y : F ι) :
    d x y = d s y + 1 ∨ d s y = d x y + 1 := by
  rw [sym x, sym s]
  exact tree_spec.dist_eq_dist_add_one_of_adj y (dist_eq_one_iff_adj.mp h)

private lemma step_unique {x y s t : F ι} (hs : d x s = 1) (ht : d x t = 1)
    (h : d x y = d s y + 1) (h' : d x y = d t y + 1) : s = t := by
  obtain ⟨p, hp⟩ := tree_spec.connected.exists_walk_length_eq_dist s y
  obtain ⟨q, hq⟩ := tree_spec.connected.exists_walk_length_eq_dist t y
  have a := (Walk.cons (dist_eq_one_iff_adj.mp hs) p).isPath_of_length_eq_dist
    (by rw [Walk.length_cons, hp]; exact h.symm)
  have b := (Walk.cons (dist_eq_one_iff_adj.mp ht) q).isPath_of_length_eq_dist
    (by rw [Walk.length_cons, hq]; exact h'.symm)
  have e := congrArg Subtype.val
    ((tree_spec.isAcyclic.subsingleton_path _ _).elim ⟨_, a⟩ ⟨_, b⟩)
  simpa using congrArg (fun w => Walk.getVert w 1) e

-- Crossing an edge separating two vertices accounts for all of their distance.
private lemma fork {x s a b : F ι} (h : d x s = 1) (ha : d x a = d s a + 1)
    (hb : d s b = d x b + 1) : d a b = d x a + d x b := by
  by_cases e : d s a = 0
  · obtain rfl := zero.mp e
    omega
  obtain ⟨t, ht, hta⟩ := step (Nat.pos_of_ne_zero e)
  have htb : d t b = d s b + 1 := by
    refine (dichotomy ht b).resolve_left fun he => ?_
    have et := step_unique ((sym s x).trans h) ht hb he
    subst t
    omega
  have := fork ht hta htb
  omega
termination_by d x a

private lemma cut (x y : F ι) (i : ℕ) (hi : i ≤ d x y) :
    ∃ a, d x a = i ∧ d x y = i + d a y := by
  induction i generalizing x with
  | zero => exact ⟨x, self x, by simp⟩
  | succ i ih =>
    obtain ⟨s, hs, hy⟩ := step (show 0 < d x y by omega)
    obtain ⟨a, ha, ha'⟩ := ih s (by omega)
    have := tri x s a
    have := tri x a y
    exact ⟨a, by omega, by omega⟩

private lemma tripod (x y z : F ι) : ∃ a, d x y = d x a + d a y ∧
    d x z = d x a + d a z ∧ d y z = d a y + d a z := by
  by_cases e : d x y = 0
  · obtain rfl := zero.mp e
    exact ⟨x, by simp⟩
  obtain ⟨s, h, hy⟩ := step (Nat.pos_of_ne_zero e)
  rcases dichotomy h z with hz | hz
  · obtain ⟨a, ha, hb, hc⟩ := tripod s y z
    have := tri x a y
    have := tri x s a
    exact ⟨a, by omega, by omega, hc⟩
  · exact ⟨x, by simp, by simp, fork h hy hz⟩
termination_by d x y

private lemma four (x y a b : F ι) : d x y + d a b ≤
    max (d x a + d y b) (d x b + d y a) := by
  by_cases e : d x y = 0
  · obtain rfl := zero.mp e
    have := tri a x b
    rw [sym a x] at this
    omega
  obtain ⟨s, h, hy⟩ := step (Nat.pos_of_ne_zero e)
  rcases dichotomy h a with ha | ha
  · rcases dichotomy h b with hb | hb
    · have := four s y a b
      omega
    · have := fork h hy hb
      have := tri a x b
      rw [sym a x] at this
      omega
  · have := fork h hy ha
    have := tri a x b
    rw [sym a x] at this
    omega
termination_by d x y

private lemma common {p x y a : F ι} (ha : d p x = d p a + d a x)
    (h : 2 * d p a + d x y ≤ d p x + d p y) : d p y = d p a + d a y := by
  have := four p x a y
  rw [sym x a] at this
  have := tri p a y
  omega

private lemma along {p x a b : F ι} (ha : d p x = d p a + d a x)
    (hb : d p x = d p b + d b x) (hle : d p a ≤ d p b) : d p b = d p a + d a b := by
  apply common ha
  rw [sym x b]
  omega

private lemma unique {p x a b : F ι} (ha : d p x = d p a + d a x)
    (hb : d p x = d p b + d b x) (he : d p a = d p b) : a = b :=
  zero.mp (by have := along ha hb he.le; omega)

private lemma minimize {α : Type} [Nonempty α] (f : α → ℕ) : ∃ p, ∀ q, f p ≤ f q := by
  classical
  have h : ∃ n, ∃ x, f x = n := ⟨_, Classical.arbitrary α, rfl⟩
  obtain ⟨p, hp⟩ := Nat.find_spec h
  exact ⟨p, fun q => hp.symm ▸ Nat.find_min' h ⟨q, rfl⟩⟩

/-! ### Displacement of powers -/

private def m (p g : F ι) := d p (g * p)

@[simp] private lemma m_one (p : F ι) : m p 1 = 0 := by simp [m]

private lemma swap (g x y : F ι) : d (g⁻¹ * x) y = d x (g * y) := by
  rw [← left g, mul_inv_cancel_left]

@[simp] private lemma m_inv (p g : F ι) : m p g⁻¹ = m p g := by
  rw [m, sym, swap, m]

private lemma m_mul (p g h : F ι) : m p (g * h) ≤ m p g + m p h := by
  unfold m
  rw [mul_assoc]
  exact (tri p (g * p) _).trans_eq (by rw [left])

private lemma m_change (p q g : F ι) : m p g ≤ m q g + 2 * d p q := by
  unfold m
  have := tri p q (g * p)
  have := tri q (g * q) (g * p)
  rw [left, sym q p] at this
  omega

private lemma m_conj (p u g : F ι) : m (u * p) (u * g * u⁻¹) = m p g := by
  simp only [m, mul_assoc, inv_mul_cancel_left, left]

private lemma m_zero {p g : F ι} : m p g = 0 ↔ g = 1 := by
  rw [m, zero, eq_comm, mul_eq_right]

private lemma m_gap (p g : F ι) : d (g⁻¹ * p) (g * p) = m p (g ^ 2) := by
  rw [swap, m, sq, mul_assoc]

-- The midpoint of an edge cannot be inverted: that would make the square fix a vertex.
private lemma middle {p g : F ι} (hg : g ≠ 1) :
    ∃ a, 2 * d p a + m a g = m p g ∧ m p (g ^ 2) = m p g + m a g := by
  obtain ⟨a, h, h', hf⟩ := tripod p (g⁻¹ * p) (g * p)
  rw [m_gap] at hf
  have he : d p (g⁻¹ * p) = d p (g * p) := m_inv _ _
  have ha : d p (g * p) = d p (g * a) + d (g * a) (g * p) := by
    rw [left, ← swap g p a, sym a p, sym (g⁻¹ * p) a]
    omega
  have hb : d p (g⁻¹ * p) = d p (g⁻¹ * a) + d (g⁻¹ * a) (g⁻¹ * p) := by
    rw [left, sym p (g⁻¹ * a), swap, sym a p]
    omega
  have h1 : d p (g * a) = d a (g⁻¹ * p) := by rw [← swap, sym]
  have h2 : d p (g⁻¹ * a) = d a (g * p) := by rw [sym, swap]
  have hlt : d p a < d p (g * a) := by
    by_contra! hn
    have hu := along ha h' hn
    have hv := along hb h (by omega)
    have heq := unique hu hv (by omega)
    have eg : g ^ 2 = 1 := by
      apply mul_right_cancel (b := a)
      rw [sq, mul_assoc, heq, mul_inv_cancel_left, one_mul]
    exact hg (by simpa using eg)
  have := along h' ha hlt.le
  refine ⟨a, ?_, ?_⟩ <;> unfold m at * <;> omega

private lemma grow {g : F ι} (p : F ι) (hg : g ≠ 1) (n : ℕ) :
    m p (g ^ (n + 2)) + m p g = m p (g ^ (n + 1)) + m p (g ^ 2) := by
  obtain ⟨a, _, ha⟩ := middle (p := p) hg
  have hp := mt (m_zero (p := a)).mp hg
  induction n with
  | zero => simp [add_comm]
  | succ n ih =>
    change m p (g ^ (n + 3)) + m p g = m p (g ^ (n + 2)) + m p (g ^ 2)
    let x := g ^ (n + 1) * p
    have e (k : ℕ) : d x (g ^ (n + 1 + k) * p) = m p (g ^ k) := by
      rw [pow_add, mul_assoc, show x = _ from rfl, left, m]
    have h1 : d x (g ^ (n + 2) * p) = m p (g ^ 1) := e 1
    have h2 : d x (g ^ (n + 3) * p) = m p (g ^ 2) := e 2
    rw [pow_one] at h1
    have h3 : d (g ^ (n + 2) * p) (g ^ (n + 3) * p) = m p g := by
      rw [pow_succ g (n + 2), mul_assoc, left, m]
    have l := four p (g ^ (n + 2) * p) x (g ^ (n + 3) * p)
    have u := four p (g ^ (n + 3) * p) x (g ^ (n + 2) * p)
    rw [sym (g ^ (n + 2) * p) x] at l
    rw [sym (g ^ (n + 3) * p) x, sym (g ^ (n + 3) * p) (g ^ (n + 2) * p)] at u
    unfold x at *
    unfold m at *
    omega

private def foot (g : F ι) := (minimize fun p => m p g).choose

private def len (g : F ι) := m (foot g) g

private lemma lower (p g : F ι) : len g ≤ m p g :=
  (minimize fun p => m p g).choose_spec p

private lemma realizes (g : F ι) : m (foot g) g = len g := rfl

@[simp] private lemma len_zero {g : F ι} : len g = 0 ↔ g = 1 := m_zero

private lemma positive {g : F ι} (h : g ≠ 1) : 0 < len g := Nat.pos_of_ne_zero (mt len_zero.mp h)

@[simp] private lemma len_inv (g : F ι) : len g⁻¹ = len g := by
  apply le_antisymm
  · exact (lower (foot g) g⁻¹).trans_eq (m_inv _ _)
  · exact (lower (foot g⁻¹) g).trans_eq (m_inv _ _).symm

private lemma len_conj (u g : F ι) : len (u * g * u⁻¹) = len g := by
  apply le_antisymm
  · exact (lower (u * foot g) _).trans_eq (m_conj _ _ _)
  · have h := lower (u⁻¹ * foot (u * g * u⁻¹)) g
    rw [← m_conj _ u g, mul_inv_cancel_left] at h
    exact h

private lemma linear {p g a : F ι} (hg : g ≠ 1) (h : m p (g ^ 2) = m p g + m a g)
    (n : ℕ) : m p (g ^ (n + 1)) = m p g + n * m a g := by
  induction n with
  | zero => simp
  | succ n ih =>
    have H := grow p hg n
    rw [Nat.succ_mul]
    change m p (g ^ (n + 2)) = _
    omega

private lemma power (p g : F ι) (n : ℕ) : m p (g ^ (n + 1)) = m p g + n * len g := by
  by_cases hg : g = 1
  · simp [hg, len]
  obtain ⟨a, h, ha⟩ := middle (p := p) hg
  let q := foot g
  obtain ⟨b, hq, hb⟩ := middle (p := q) hg
  have he : m b g = len g := by
    have := lower b g
    have : m q g = len g := rfl
    omega
  suffices m a g = len g by rw [linear hg ha n, this]
  let k := 2 * d p q + len g + 1
  have H := m_change p q (g ^ (k + 1))
  rw [linear hg ha, linear hg hb, he, show m q g = len g from rfl] at H
  refine le_antisymm (le_of_not_gt fun hgt => ?_) (lower a g)
  have hk := Nat.mul_le_mul_left k hgt
  rw [Nat.mul_succ] at hk
  unfold k at *
  omega

private lemma next_power {k : ℕ} (hk : 0 < k) (p g : F ι) :
    m p (g ^ (k + 1)) = m p (g ^ k) + len g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [power, power, Nat.succ_mul, add_assoc]

private lemma power_axis {p g : F ι} (h : m p g = len g) (k : ℕ) :
    m p (g ^ k) = k * len g := by
  cases k with
  | zero => simp
  | succ k => rw [power, h, Nat.succ_mul, add_comm]

private lemma power_lower (p g : F ι) (k : ℕ) : k * len g ≤ m p (g ^ k) := by
  cases k with
  | zero => simp
  | succ k => rw [power, Nat.succ_mul, add_comm]; exact Nat.add_le_add_right (lower _ _) _

-- On the central portion of the path to a power, one step of the translation advances
-- exactly its minimum displacement. The ends may each lose half the excess displacement.
private lemma shift {p g x : F ι} {k : ℕ} (hk : 0 < k)
    (hx : m p (g ^ k) = d p x + d x (g ^ k * p))
    (hl : m p g ≤ 2 * d p x + len g)
    (hr : 2 * d p x + len g + m p g ≤ 2 * m p (g ^ k)) :
    d p (g * x) = d p x + len g ∧ m p (g ^ k) = d p (g * x) + d (g * x) (g ^ k * p) := by
  have hn := next_power hk p g
  have hs : d (g ^ (k + 1) * p) (g * p) = m p (g ^ k) := by
    rw [pow_succ', mul_assoc, left, sym, m]
  have ht : d (g ^ (k + 1) * p) (g * x) = d x (g ^ k * p) := by
    rw [pow_succ', mul_assoc, left, sym]
  have hu : d (g ^ (k + 1) * p) (g ^ k * p) = m p g := by
    rw [pow_succ, mul_assoc, left, sym, m]
  have he : d (g ^ (k + 1) * p) (g * p) = d (g ^ (k + 1) * p) (g * x) + d (g * x) (g * p) := by
    rw [hs, ht, left, sym x p, hx, add_comm]
  have he' := common (y := p) he (by
    rw [sym (g * p) p, sym _ p]; unfold m at *; omega)
  rw [sym _ p, sym (g * x) p, sym (g ^ (k + 1) * p) (g * x)] at he'
  rw [sym (g ^ (k + 1) * p) (g * x)] at ht
  unfold m at *
  refine ⟨by omega, common (x := g ^ (k + 1) * p) (by omega) (by omega)⟩

private lemma identify {p g h : F ι} {k l t : ℕ} (hk : 0 < k) (hl : 0 < l)
    (he : len g = len h) (hg : m p g ≤ 2 * t + len g) (hh : m p h ≤ 2 * t + len h)
    (ho : 2 * (t + len g) + d (g ^ k * p) (h ^ l * p) ≤ m p (g ^ k) + m p (h ^ l))
    (hg' : 2 * t + len g + m p g ≤ 2 * m p (g ^ k))
    (hh' : 2 * t + len h + m p h ≤ 2 * m p (h ^ l)) : g = h := by
  obtain ⟨x, hx, ax⟩ := cut p (g ^ k * p) t (by unfold m at *; omega)
  rw [← hx] at ax
  have bx := common (y := h ^ l * p) ax (by unfold m at *; omega)
  obtain ⟨ag, ag'⟩ := shift hk ax (hx.symm ▸ hg) (by rw [hx]; exact hg')
  obtain ⟨bh, bh'⟩ := shift hl bx (hx.symm ▸ hh) (by rw [hx]; exact hh')
  have c := common (y := h ^ l * p) ag' (by unfold m at *; omega)
  exact mul_right_cancel (unique c bh' (by omega))

private lemma different {p g h : F ι} {k l D B : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hg : len g = D) (hh : len h = D) (ag : m p g ≤ B) (ah : m p h ≤ B)
    (kg : 2 * (B + D) ≤ m p (g ^ k)) (lh : 2 * (B + D) ≤ m p (h ^ l)) (ne : g ≠ h) :
    m p (g ^ k) + m p (h ^ l) < 2 * (B + D) + d (g ^ k * p) (h ^ l * p) := by
  by_contra! hn
  exact ne (identify (p := p) (t := B) hk hl (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega))

private lemma no_reverse {g : F ι} (hg : g ≠ 1) (u : F ι) : u * g * u⁻¹ ≠ g⁻¹ := by
  intro h
  have hm : u * g = g⁻¹ * u := mul_inv_eq_iff_eq_mul.mp h
  have hm' : u * g⁻¹ = g * u := by
    rw [← mul_inv_eq_iff_eq_mul, ← inv_inv g]
    simpa [mul_assoc] using congrArg Inv.inv h
  have hc : Commute u g := by
    by_cases hu : u = 1
    · simp [hu]
    have h2 : Commute (u ^ 2) g := by
      rw [commute_iff_eq, sq, mul_assoc, hm, ← mul_assoc, hm', mul_assoc]
    exact IsFreeGroup.commute_trans ((Commute.refl u).pow_right 2) h2 (by simpa using hu)
  rw [hc.eq, mul_assoc, mul_inv_cancel, mul_one] at h
  have h2 : g ^ 2 = 1 := by rw [sq, ← inv_eq_iff_mul_eq_one]; exact h.symm
  exact hg (by simpa using h2)

-- For a noncommuting pair the two equal-length runs in its commutator cannot cancel:
-- if their endpoints were close, their common middle window would identify the runs.
private lemma comm_lower {g h : F ι} (hne : ¬ Commute g h) : len g ≤ len ⁅g ^ 8, h ^ 8⁆ := by
  have hg : g ≠ 1 := by intro e; simp [e] at hne
  have hh : h ≠ 1 := by intro e; simp [e] at hne
  let a := g⁻¹
  let b := h ^ 8 * g⁻¹ * (h ^ 8)⁻¹
  have he : len a = len b := (len_conj _ _).symm
  have hne' : a ≠ b := by
    intro e
    have h8 : Commute g⁻¹ (h ^ 8) := (mul_inv_eq_iff_eq_mul.mp e.symm).symm
    exact hne (IsFreeGroup.commute_trans (by simpa using h8.inv_left : Commute g (h ^ 8))
      ((Commute.refl h).pow_left 8) (by simpa using hh))
  let p := foot ⁅g ^ 8, h ^ 8⁆
  have hc : d (a ^ 8 * p) (b ^ 8 * p) = len ⁅g ^ 8, h ^ 8⁆ := by
    have eq : b ^ 8 = h ^ 8 * (g ^ 8)⁻¹ * (h ^ 8)⁻¹ := by
      simpa only [b, MulAut.conj_apply, inv_pow] using (map_pow (MulAut.conj (h ^ 8)) g⁻¹ 8).symm
    rw [eq, show a ^ 8 = (g ^ 8)⁻¹ by rw [inv_pow], swap, ← mul_assoc, ← mul_assoc,
      ← mul_assoc, ← commutatorElement_def]
    rfl
  have ha : len a = len g := len_inv _
  have h1 : m p (a ^ 8) = m p a + 7 * len a := power p a 7
  have h2 : m p (b ^ 8) = m p b + 7 * len b := power p b 7
  have h3 := tri p (a ^ 8 * p) (b ^ 8 * p)
  have h4 := tri p (b ^ 8 * p) (a ^ 8 * p)
  rw [sym (b ^ 8 * p) (a ^ 8 * p)] at h4
  have hp := positive hg
  by_contra! hn
  apply hne'
  apply identify (p := p) (t := max (m p a) (m p b) / 2)
    (k := 8) (l := 8) (by decide) (by decide) he <;> unfold m at * <;> omega

/-! ### A common base vertex -/

private def toward (p s g : F ι) := m p g = d s (g * p) + 1

private lemma move {p s g : F ι} (hs : d p s = 1) (hg : len g + 2 ≤ m p g)
    (h : toward p s g) : m s g + 2 = m p g ∧ toward p s (g ^ 8) ∧ toward p s (g ^ 8)⁻¹ := by
  have he : d p (g * p) = d p s + d s (g * p) := by rw [hs, add_comm]; exact h
  have hn : m p (g ^ 2) = m p g + len g := by simpa using power p g 1
  have hi := common (y := g⁻¹ * p) he (by
    rw [sym (g * p), m_gap, ← m, ← m, m_inv]; omega)
  have hm : d p (g * s) = d s (g⁻¹ * p) := by rw [← swap, sym]
  have he' : d p (g * p) = d p (g * s) + d (g * s) (g * p) := by
    rw [left, hm, sym s p, add_comm, ← hi]; exact (m_inv _ _).symm
  have e : d p (g⁻¹ * p) = d p (g * p) := m_inv _ _
  have hh := along he he' (by unfold m at *; omega)
  have lift (a : F ι) (ha : d p (a * p) = d p s + d s (a * p))
      (hp : 2 ≤ m p a) : toward p s (a ^ 8) := by
    have h7 : m p (a ^ 7) = m p a + 6 * len a := power p a 6
    have h8 : m p (a ^ 8) = m p a + 7 * len a := power p a 7
    have h' := common (y := a ^ 8 * p) ha (by
      rw [show d (a * p) (a ^ 8 * p) = m p (a ^ 7) by rw [pow_succ' a 7, mul_assoc, left, m]]
      unfold m at *; omega)
    unfold toward m
    omega
  exact ⟨by unfold m at *; omega, lift _ he (by omega), by
    rw [← inv_pow]; exact lift _ hi (by rw [m_inv]; omega)⟩

private lemma joint {p s a b : F ι} (hs : d p s = 1) (ha : toward p s a⁻¹)
    (hb : ¬ toward p s b) : m p (a * b) = m p a + m p b := by
  have h := fork hs ha ((dichotomy hs (b * p)).resolve_left hb)
  rw [swap, ← mul_assoc, ← m, ← m, ← m, m_inv] at h
  exact h

private lemma extend {p a b c : F ι} (h : m p (a * b) = m p a + m p b)
    (h' : m p (b * c) = m p b + m p c) (hb : 0 < m p b) :
    m p (a * b * c) = m p (a * b) + m p c := by
  have e := four p (a * b * p) (a * p) (a * b * c * p)
  rw [← m, ← m, ← m, mul_assoc (a * b) c, left, mul_assoc a b p, left,
    mul_assoc a b (c * p), left, ← mul_assoc, sym (b * p) p, ← m, ← m, ← m] at e
  have := m_mul p (a * b) c
  omega

private lemma straight {p a b : F ι} (ha : 0 < m p a) (hb : 0 < m p b)
    (h : m p (a * b) = m p a + m p b) (h' : m p (b * a) = m p b + m p a) :
    len (a * b) = m p a + m p b := by
  have e := extend h h' hb
  have e' := extend e h ha
  have hf : m p ((a * b) ^ 2) = m p (a * b) + len (a * b) := by
    simpa using power p (a * b) 1
  rw [sq, ← mul_assoc (a * b)] at hf
  omega

private lemma separated {p s t x y : F ι} (hs : d p s = 1) (ht : d p t = 1) (hst : s ≠ t)
    (hx : len x + 2 ≤ m p x) (hy : len y + 2 ≤ m p y)
    (h : toward p s x) (h' : toward p t y) : m p x ≤ len ⁅x ^ 8, y ^ 8⁆ := by
  obtain ⟨_, xa, xb⟩ := move hs hx h
  obtain ⟨_, ya, yb⟩ := move ht hy h'
  have ns {z} (hz : toward p t z) : ¬toward p s z := fun H => hst (step_unique hs ht H hz)
  have nt {z} (hz : toward p s z) : ¬toward p t z := fun H => hst (step_unique hs ht hz H)
  have ma : m p (x ^ 8) = m p x + 7 * len x := power p x 7
  have mb : m p (y ^ 8) = m p y + 7 * len y := power p y 7
  let a := x ^ 8
  let b := y ^ 8
  have ab := joint hs xb (ns ya)
  have ba := joint ht yb (nt xb)
  have cd := joint (a := a⁻¹) hs (by rw [inv_inv]; exact xa) (ns yb)
  have dc := joint (a := b⁻¹) ht (by rw [inv_inv]; exact ya) (nt xa)
  have leftRun : m p ((a * b) * (a⁻¹ * b⁻¹)) = m p (a * b) + m p (a⁻¹ * b⁻¹) := by
    rw [← mul_assoc, extend (extend ab ba (by omega)) cd (by rw [m_inv]; omega),
      extend ab ba (by omega), cd, add_assoc]
  have rightRun : m p (a⁻¹ * b⁻¹ * (a * b)) = m p (a⁻¹ * b⁻¹) + m p (a * b) := by
    rw [← mul_assoc, extend (extend cd dc (by rw [m_inv]; omega)) ab (by omega),
      extend cd dc (by rw [m_inv]; omega), ab, add_assoc]
  rw [commutatorElement_def, mul_assoc (x ^ 8 * y ^ 8)]
  change m p x ≤ len (a * b * (a⁻¹ * b⁻¹))
  rw [straight (by rw [ab]; omega) (by rw [cd, m_inv, m_inv]; omega) leftRun rightRun,
    ab]
  omega

-- At a vertex minimizing the maximum displacement, a long displacement must be opposed
-- by another long one. Their commutator then runs straight through that vertex.
private lemma center [Finite ι] (x : ι → F ι) {L : ℕ} (hL : 0 < L)
    (hc : ∀ i j, len ⁅x i ^ 8, x j ^ 8⁆ ≤ L) (hg : ∀ i, len (x i) ≤ L) :
    ∃ p, ∀ i, m p (x i) ≤ 4 * L := by
  let _ := Fintype.ofFinite ι
  let f := fun p => Finset.univ.sup fun i => m p (x i)
  obtain ⟨p, hp⟩ := minimize f
  have bound (i : ι) : m p (x i) ≤ f p := Finset.le_sup (f := fun i => m p (x i)) (by simp)
  refine ⟨p, fun i => ?_⟩
  by_contra! hl
  have ha := hg i
  obtain ⟨s, hs, he⟩ := step (show 0 < d p (x i * p) from by change 0 < m p (x i); omega)
  have hf := hp s
  have hi := bound i
  obtain ⟨j, hj⟩ : ∃ j, f p ≤ m s (x j) := by
    by_contra! hn
    have : f s ≤ f p - 1 := Finset.sup_le fun j _ => by have := hn j; omega
    omega
  have hq := m_change s p (x j)
  rw [sym s p] at hq
  have hx := hg j
  obtain ⟨t, ht, he'⟩ := step (show 0 < d p (x j * p) from by change 0 < m p (x j); omega)
  by_cases e : s = t
  · subst t
    have := (move (g := x j) hs (by omega) he').1
    have := bound j
    omega
  have := separated (x := x i) (y := x j) hs ht e (by omega) (by omega) he he'
  exact absurd (hc i j) (by omega)

/-! ### Counting disjoint copies of a directed segment -/

-- A segment labelled t starting at a ends at a * t. Consecutive copies may share
-- an endpoint. Using endpoints rather than edges makes a cut cost at most one copy.
private inductive Pack (t : F ι) : F ι → F ι → ℕ → Prop where
  | nil (x y) : Pack t x y 0
  | cons {x y a b n} (lab : a * t = b) (fit : d x y = d x a + d a b + d b y)
      (tail : Pack t b y n) : Pack t x y (n + 1)

private lemma Pack.bound {t x y : F ι} {n : ℕ} (h : Pack t x y n) : n * d 1 t ≤ d x y := by
  induction h with
  | nil => simp
  | @cons x y a b n lab fit _ ih =>
    have : d a b = d 1 t := by rw [← lab, ← left a 1 t, mul_one]
    rw [Nat.succ_mul]
    omega

private lemma Pack.translate {t x y : F ι} {n : ℕ} (h : Pack t x y n) (g : F ι) :
    Pack t (g * x) (g * y) n := by
  induction h with
  | nil => exact .nil ..
  | @cons x y a b n lab fit _ ih =>
    exact .cons (a := g * a) (by rw [mul_assoc, lab]) (by simp only [left, fit]) ih

private lemma Pack.before {t x y : F ι} {n : ℕ} (h : Pack t x y n) {p : F ι}
    (hp : d p y = d p x + d x y) : Pack t p y n := by
  cases h with
  | nil => exact .nil ..
  | @cons _ _ a b n lab fit tail =>
    have := tri p x a
    have := tri p a b
    have := tri p b y
    exact .cons lab (by omega) tail

private lemma Pack.add {t x y : F ι} {n : ℕ} (h : Pack t x y n) {z : F ι} {k : ℕ}
    (h' : Pack t y z k) (he : d x z = d x y + d y z) : Pack t x z (n + k) := by
  induction h with
  | nil => rw [zero_add]; exact h'.before he
  | @cons x y a b n lab fit _ ih =>
    have := tri b y z
    have := tri x a b
    have := tri x b z
    rw [Nat.succ_add]
    exact .cons lab (by omega) (ih h' (by omega))

private lemma Pack.split {t x y : F ι} {n : ℕ} (h : Pack t x y n) {z : F ι}
    (hz : d x y = d x z + d z y) :
    ∃ i j, Pack t x z i ∧ Pack t z y j ∧ n ≤ i + j + 1 := by
  induction h with
  | nil => exact ⟨0, 0, .nil .., .nil .., by omega⟩
  | @cons x y a b n lab fit tail ih =>
    have := tri x a b
    have := tri x b y
    have := tri x a y
    have := tri a b y
    have hb : d x y = d x b + d b y := by omega
    rcases le_total (d x b) (d x z) with e | e
    · have := along hb hz e
      obtain ⟨i, j, hi, hj, hk⟩ := ih (by omega)
      exact ⟨i + 1, j, .cons lab (by omega) hi, hj, by omega⟩
    · have := along hz hb e
      rcases le_total (d x a) (d x z) with _ | ea
      · exact ⟨0, n, .nil .., tail.before (by omega), by omega⟩
      · have := along hz (x := y) (b := a) (by omega) ea
        exact ⟨0, n + 1, .nil .., .cons lab (by omega) tail, by omega⟩

private def copies (t x y : F ι) : ℕ := by
  classical
  exact Nat.findGreatest (Pack t x y) (d x y)

private lemma packed (t x y : F ι) : Pack t x y (copies t x y) := by
  classical
  exact Nat.findGreatest_spec (Nat.zero_le _) (.nil ..)

private lemma Pack.le {t x y : F ι} {n : ℕ} (h : Pack t x y n) (ht : t ≠ 1) :
    n ≤ copies t x y := by
  classical
  have hp : 0 < d 1 t := Nat.pos_of_ne_zero (mt zero.mp (Ne.symm ht))
  exact Nat.le_findGreatest ((Nat.le_mul_of_pos_right _ hp).trans h.bound) h

private lemma copies_left {t : F ι} (ht : t ≠ 1) (g x y : F ι) :
    copies t (g * x) (g * y) = copies t x y := by
  have h := ((packed t (g * x) (g * y)).translate g⁻¹).le ht
  rw [inv_mul_cancel_left, inv_mul_cancel_left] at h
  exact le_antisymm h (((packed t x y).translate g).le ht)

private def score (t x y : F ι) : ℤ := (copies t x y : ℤ) - copies t y x

private lemma score_left {t : F ι} (ht : t ≠ 1) (g x y : F ι) :
    score t (g * x) (g * y) = score t x y := by simp only [score, copies_left ht]

private lemma score_sym (t x y : F ι) : score t x y = -score t y x := by
  simp [score]

private lemma score_cut {t x y z : F ι} (ht : t ≠ 1) (h : d x y = d x z + d z y) :
    |score t x y - score t x z - score t z y| ≤ 1 := by
  have H {a b : F ι} (e : d a b = d a z + d z b) :
      copies t a z + copies t z b ≤ copies t a b ∧
      copies t a b ≤ copies t a z + copies t z b + 1 := by
    obtain ⟨i, j, hi, hj, hk⟩ := (packed t a b).split e
    exact ⟨((packed t a z).add (packed t z b) e).le ht, by
      have := hi.le ht; have := hj.le ht; omega⟩
  have := H h
  have := H (a := y) (b := x) (by rw [sym y x, sym y z, sym z x, add_comm, h])
  rw [abs_le]
  unfold score
  omega

private lemma defect {t : F ι} (ht : t ≠ 1) (x y z : F ι) :
    |score t x z - score t x y - score t y z| ≤ 3 := by
  obtain ⟨a, h, h', h''⟩ := tripod x y z
  rw [sym a y] at h''
  have h1 := abs_le.mp (score_cut ht h)
  have h2 := abs_le.mp (score_cut ht h')
  have h3 := abs_le.mp (score_cut ht h'')
  rw [score_sym t a y] at h1
  rw [abs_le]
  omega

private def value (t p g : F ι) := score t p (g * p)

private lemma value_mul {t : F ι} (ht : t ≠ 1) (p g h : F ι) :
    |value t p (g * h) - value t p g - value t p h| ≤ 3 := by
  unfold value
  rw [mul_assoc, ← score_left ht g p (h * p)]
  exact defect ht _ _ _

private lemma value_inv {t : F ι} (ht : t ≠ 1) (p g : F ι) :
    value t p g⁻¹ = -value t p g := by
  unfold value
  rw [← score_left ht g p (g⁻¹ * p), mul_inv_cancel_left, score_sym]

private lemma value_base {t : F ι} (ht : t ≠ 1) (p q g : F ι) :
    |value t p g - value t q g| ≤ 6 := by
  have h1 := abs_le.mp (defect ht p q (g * q))
  have h2 := abs_le.mp (defect ht p (g * p) (g * q))
  rw [score_left ht] at h2
  unfold value
  rw [abs_le]
  omega

private lemma value_comm {t : F ι} (ht : t ≠ 1) (p g h : F ι) : |value t p ⁅g, h⁆| ≤ 9 := by
  have h1 := abs_le.mp (value_mul ht p g h)
  have h2 := abs_le.mp (value_mul ht p (g * h) g⁻¹)
  have h3 := abs_le.mp (value_mul ht p (g * h * g⁻¹) h⁻¹)
  rw [value_inv ht] at h2 h3
  rw [commutatorElement_def, abs_le]
  omega

private lemma label (a t : F ι) : d a (a * t) = d 1 t := by rw [← left a 1 t, mul_one]

private lemma fits_le {t x y : F ι} (h : 0 < copies t x y) : d 1 t ≤ d x y :=
  (Nat.le_mul_of_pos_left _ h).trans (packed t x y).bound

private lemma monotone {t x y z : F ι} (ht : t ≠ 1) (h : d x y = d x z + d z y) :
    copies t x z + copies t z y ≤ copies t x y :=
  ((packed t x z).add (packed t z y) h).le ht

-- A translate of t lies on a positively oriented segment for g.
private def Hits (t g : F ι) : Prop :=
  ∃ (a : F ι) (k : ℕ), m a g = len g ∧ m a (g ^ k) = d 1 t + d (a * t) (g ^ k * a)

private lemma hit {p g t : F ι} {k : ℕ} (ht : t ≠ 1) (h : m p g = len g)
    (hl : len g ≤ d 1 t) (hc : 0 < copies t p (g ^ k * p)) : Hits t g := by
  have hk : 0 < k := by
    have := fits_le hc
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e, pow_zero, one_mul, self] at this
    exact ht (zero.mp (by omega)).symm
  obtain ⟨a, b, lab, fit⟩ : ∃ a b, a * t = b ∧
      d p (g ^ k * p) = d p a + d a b + d b (g ^ k * p) := by
    generalize he : copies t p (g ^ k * p) = n at hc
    have hp := packed t p (g ^ k * p)
    rw [he] at hp
    cases hp with
    | nil => omega
    | cons lab fit _ => exact ⟨_, _, lab, fit⟩
  subst b
  rw [label] at fit
  have := tri p a (g ^ k * p)
  have := tri a (a * t) (g ^ k * p)
  rw [label] at this
  have ha : d p (g ^ k * p) = d p a + d a (g ^ k * p) := by omega
  obtain ⟨h1, h2⟩ := shift hk ha (by omega) (by unfold m at *; omega)
  have h3 := along ha h2 (by omega)
  have hm : m a g = len g := by unfold m; omega
  refine ⟨a, k, hm, ?_⟩
  have hv := power_axis hm k
  have hw := power_axis h k
  have := tri a (a * t) (g ^ k * a)
  rw [label] at this
  have := tri (a * t) (g ^ k * p) (g ^ k * a)
  rw [left] at this
  unfold m at *
  omega

private lemma hit_back {p g t : F ι} {k : ℕ} (ht : t ≠ 1) (h : m p g = len g)
    (hl : len g ≤ d 1 t) (hc : 0 < copies t (g ^ k * p) p) : Hits t g⁻¹ := by
  rw [← copies_left ht (g ^ k)⁻¹, inv_mul_cancel_left, ← inv_pow] at hc
  exact hit ht (by rw [m_inv, len_inv, h]) (by rw [len_inv]; exact hl) hc

private lemma initial {a g t : F ι} {k : ℕ} (ht : t ≠ 1) (h : m a g = len g)
    (hl : len g ≤ d 1 t) (he : m a (g ^ k) = d 1 t + d (a * t) (g ^ k * a)) :
    d 1 t = d 1 (a⁻¹ * g * a) + d (a⁻¹ * g * a) t ∧ d 1 (a⁻¹ * g * a) = len g := by
  cases k with
  | zero =>
    simp only [pow_zero, m_one] at he
    exact False.elim (ht (zero.mp (by omega)).symm)
  | succ k =>
    have hx : d a (g ^ (k + 1) * a) = d a (g * a) + d (g * a) (g ^ (k + 1) * a) := by
      rw [← m, ← m, power, pow_succ', mul_assoc, left, ← m, power_axis h]
    have hy := along hx (b := a * t) (by rw [label]; exact he) (by rw [label, ← m, h]; exact hl)
    rw [label] at hy
    rw [← left a 1 (a⁻¹ * g * a), ← left a (a⁻¹ * g * a) t, mul_one,
      ← mul_assoc, mul_inv_cancel_left]
    exact ⟨hy, h⟩

private lemma one_way {g t : F ι} (ht : t ≠ 1) (hg : g ≠ 1) (hl : len g ≤ d 1 t)
    (ha : Hits t g) (hb : Hits t g⁻¹) : False := by
  obtain ⟨a, _, am, ae⟩ := ha
  obtain ⟨b, _, bm, be⟩ := hb
  obtain ⟨h1, h2⟩ := initial ht am hl ae
  obtain ⟨h3, h4⟩ := initial ht bm (by rw [len_inv]; exact hl) be
  rw [len_inv] at h4
  have eq := unique h1 h3 (h2.trans h4.symm)
  apply no_reverse hg (b * a⁻¹)
  calc
    _ = b * (a⁻¹ * g * a) * b⁻¹ := by group
    _ = g⁻¹ := by rw [eq]; group

private lemma repeat_copies {a g t : F ι} {k : ℕ} (ht : t ≠ 1) (h : m a g = len g)
    (hc : 0 < copies t a (g ^ k * a)) (n : ℕ) : n ≤ copies t a (g ^ (k * n) * a) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have he : d a (g ^ (k * (n + 1)) * a) =
        d a (g ^ (k * n) * a) + d (g ^ (k * n) * a) (g ^ (k * (n + 1)) * a) := by
      rw [← m, ← m, power_axis h, power_axis h, Nat.mul_succ, pow_add,
        mul_assoc (g ^ (k * n)), left, ← m, power_axis h, Nat.add_mul]
    have hu := monotone ht he
    rw [Nat.mul_succ, pow_add, mul_assoc, copies_left ht] at hu
    rw [Nat.mul_succ, pow_add, mul_assoc]
    omega

private lemma single_copy {a b t : F ι} (ht : t ≠ 1) (e : a * t = b) :
    0 < copies t a b :=
  (Pack.cons e (by simp) (Pack.nil b b)).le ht

private lemma axis_order {a g : F ι} {i j : ℕ} (h : m a g = len g) (hij : i ≤ j) :
    d a (g ^ j * a) = d a (g ^ i * a) + d (g ^ i * a) (g ^ j * a) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [← m, ← m, power_axis h, power_axis h, pow_add, mul_assoc, left, ← m, power_axis h,
    Nat.add_mul]

private lemma reverse_zero {a g t : F ι} {k : ℕ} (ht : t ≠ 1) (hg : g ≠ 1)
    (h : m a g = len g) (hl : len g ≤ d 1 t) (hh : Hits t g) : copies t (g ^ k * a) a = 0 := by
  by_contra! hn
  exact one_way ht hg hl hh (hit_back ht h hl (Nat.pos_of_ne_zero hn))

private lemma period_bound {a g t : F ι} {k : ℕ} (h : m a g = len g) (hg : g ≠ 1)
    (he : m a (g ^ k) = d 1 t + d (a * t) (g ^ k * a)) (hc : ∃ u v : F ι, t = ⁅u, v⁆) :
    d 1 t < 10 * len g := by
  by_contra! hl
  have hk : 10 ≤ k := by
    rw [power_axis h] at he
    exact Nat.le_of_mul_le_mul_right (hl.trans (by omega)) (positive hg)
  let u := a⁻¹ * g * a
  have lab : a * u = g * a := by unfold u; group
  have hu : d 1 u = len g := by rw [← label a, lab]; exact h
  have hn : u ≠ 1 := by intro e; rw [e, self] at hu; exact (positive hg).ne hu
  have hh : Hits u g := ⟨a, 1, h, by rw [pow_one, lab, self, hu, h, add_zero]⟩
  have ht : d a (g ^ k * a) = d a (a * t) + d (a * t) (g ^ k * a) := by rw [label]; exact he
  have h10 := along (axis_order h hk) ht (by rw [label, ← m, power_axis h]; exact hl)
  have n := repeat_copies (k := 1) hn h (by rw [pow_one]; exact single_copy hn lab) 10
  rw [one_mul] at n
  have ff := monotone hn h10
  have rr := monotone (x := g ^ k * a) (y := a) (z := a * t) hn (by
    rw [sym _ a, sym _ (a * t), sym (a * t) a, add_comm]; exact ht)
  rw [reverse_zero hn hg h hu.ge hh] at rr
  obtain ⟨v, w, e⟩ := hc
  have bound : |score u a (a * t)| ≤ 9 := by
    rw [← score_left hn a⁻¹, inv_mul_cancel, inv_mul_cancel_left, e]
    simpa only [value, mul_one] using value_comm hn 1 v w
  rw [abs_le, score] at bound
  omega

private lemma many {g t : F ι} (ht : t ≠ 1) (hc : ∃ u v : F ι, t = ⁅u, v⁆)
    (hl : len g ≤ d 1 t) (hh : Hits t g) (p : F ι) (n : ℕ) :
    (n : ℤ) ≤ value t p (g ^ (10 * n)) + 6 := by
  obtain ⟨a, k, h, he⟩ := hh
  have hg : g ≠ 1 := by
    intro e
    rw [e, one_pow, m_one] at he
    exact ht (zero.mp (by omega)).symm
  have lt := period_bound h hg he hc
  have ht' : d a (g ^ (k + 10) * a) = d a (a * t) + d (a * t) (g ^ (k + 10) * a) := by
    have := axis_order h (Nat.le_add_right k 10)
    have := tri a (a * t) (g ^ (k + 10) * a)
    have := tri (a * t) (g ^ k * a) (g ^ (k + 10) * a)
    rw [label] at *
    unfold m at *
    omega
  have h10 := along ht' (axis_order h (Nat.le_add_left 10 k)) (by
    rw [label, ← m, power_axis h]; exact lt.le)
  have hk := monotone ht h10
  have hi := single_copy (a := a) ht rfl
  have ff := repeat_copies (k := 10) ht h (by omega) n
  have rr := reverse_zero (k := 10 * n) ht hg h hl ⟨a, k, h, he⟩
  have b := abs_le.mp (value_base ht p a (g ^ (10 * n)))
  unfold value score at *
  omega

private lemma small {g t : F ι} (ht : t ≠ 1) (hl : len g ≤ d 1 t)
    (hf : ¬Hits t g) (hr : ¬Hits t g⁻¹) (p : F ι) (k : ℕ) : |value t p (g ^ k)| ≤ 6 := by
  have hz : value t (foot g) (g ^ k) = 0 := by
    have a := not_lt.mp (mt (hit (k := k) ht (realizes g) hl) hf)
    have b := not_lt.mp (mt (hit_back (k := k) ht (realizes g) hl) hr)
    unfold value score
    omega
  simpa only [hz, sub_zero] using value_base ht p (foot g) (g ^ k)

private lemma upper {g t : F ι} (ht : t ≠ 1) (hl : len g ≤ d 1 t) (p : F ι) (k : ℕ) :
    |value t p (g ^ k)| ≤ (k : ℤ) + 6 := by
  have hp : 0 < d 1 t := Nat.pos_of_ne_zero (mt zero.mp (Ne.symm ht))
  let q := foot g
  have hq : d q (g ^ k * q) ≤ k * d 1 t :=
    (power_axis (realizes g) k).trans_le (Nat.mul_le_mul_left _ hl)
  have F := Nat.le_of_mul_le_mul_right ((packed t q (g ^ k * q)).bound.trans hq) hp
  have R := Nat.le_of_mul_le_mul_right
    ((packed t (g ^ k * q) q).bound.trans ((sym _ _).trans_le hq)) hp
  have b := abs_le.mp (value_base ht p q (g ^ k))
  rw [abs_le]
  unfold value score at *
  omega

/-! ### The first word -/

-- Each weight dominates the total weight and possible counting errors to its right.
-- The reserve increases by ten at each descent to pay for an inactive factor.
private def budget : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, r => 11 * budget k (r + 10) + 10 * r + 209

private def anchor : List (F ι) → ℕ → F ι
  | [], _ => 1
  | g :: gs, r => g ^ (10 * (20 + r + budget gs.length (r + 10))) * anchor gs (r + 10)

private lemma anchor_cons (g : F ι) (gs : List (F ι)) (r : ℕ) :
    anchor (g :: gs) r = g ^ (10 * (20 + r + budget gs.length (r + 10))) *
      anchor gs (r + 10) := rfl

private lemma anchor_map (φ : F ι →* F ι) (gs : List (F ι)) (r : ℕ) :
    φ (anchor gs r) = anchor (gs.map φ) r := by
  induction gs generalizing r with
  | nil => exact map_one φ
  | cons g gs ih =>
    rw [List.map_cons, anchor_cons, anchor_cons, map_mul, map_pow, ih, List.length_map]

private lemma anchor_score {t : F ι} (ht : t ≠ 1) (hc : ∃ u v : F ι, t = ⁅u, v⁆)
    (p : F ι) (gs : List (F ι)) (r : ℕ) (hl : ∀ g ∈ gs, len g ≤ d 1 t) :
    |value t p (anchor gs r)| ≤ (budget gs.length r : ℤ) ∧
    ((∃ g ∈ gs, Hits t g) → (r : ℤ) ≤ |value t p (anchor gs r)|) := by
  induction gs generalizing r with
  | nil =>
    change |value t p 1| ≤ ((0 : ℕ) : ℤ) ∧ _
    simp [value, score]
  | cons g gs ih =>
    have h := hl g (by simp)
    obtain ⟨hu, hd⟩ := ih (r + 10) fun x hx => hl x (List.mem_cons_of_mem g hx)
    let n := 20 + r + budget gs.length (r + 10)
    have hb := abs_le.mp (value_mul ht p (g ^ (10 * n)) (anchor gs (r + 10)))
    have h1 := abs_le.mp (upper ht h p (10 * n))
    rw [abs_le] at hu
    rw [anchor_cons, List.length_cons, budget]
    constructor
    · rw [abs_le]
      unfold n at *
      omega
    rintro ⟨x, hx, hx'⟩
    rw [le_abs]
    by_cases ha : Hits t g
    · have := many ht hc h ha p n
      unfold n at *
      omega
    by_cases hi : Hits t g⁻¹
    · have he := many ht hc (by rw [len_inv]; exact h) hi p n
      rw [inv_pow, value_inv ht] at he
      unfold n at *
      omega
    have e := abs_le.mp (small ht h ha hi p (10 * n))
    have hs := le_abs.mp (hd ⟨x, (List.mem_cons.mp hx).resolve_left (by rintro rfl; contradiction),
      hx'⟩)
    unfold n at *
    omega

private lemma anchor_length {gs : List (F ι)} {c : F ι} (hm : c ∈ gs) (hn : c ≠ 1)
    (hc : ∃ a b : F ι, c = ⁅a, b⁆) (hl : ∀ g ∈ gs, len g ≤ len c) :
    len c ≤ len (anchor gs 1) := by
  let a := foot c
  let t := a⁻¹ * c * a
  have he : a * t = c * a := by unfold t; group
  have hd : d 1 t = len c := by rw [← label a, he]; exact realizes c
  have ht : t ≠ 1 := by intro e; rw [e, self] at hd; exact (positive hn).ne hd
  have hc' : ∃ u v : F ι, t = ⁅u, v⁆ := by
    obtain ⟨u, v, e⟩ := hc
    refine ⟨MulAut.conj a⁻¹ u, MulAut.conj a⁻¹ v, ?_⟩
    rw [← map_commutatorElement, ← e, MulAut.conj_apply, inv_inv]
  have hh : Hits t c := ⟨a, 1, realizes c, by rw [pow_one, he, self, hd, add_zero]; rfl⟩
  let p := foot (anchor gs 1)
  have H := (anchor_score ht hc' p gs 1 (by rw [hd]; exact hl)).2 ⟨c, hm, hh⟩
  by_contra! lt
  have hf : copies t p (anchor gs 1 * p) = 0 := by
    by_contra! h
    exact lt.not_ge (hd.symm.trans_le (fits_le (Nat.pos_of_ne_zero h)))
  have hr : copies t (anchor gs 1 * p) p = 0 := by
    by_contra! h
    exact lt.not_ge (hd.symm.trans_le ((fits_le (Nat.pos_of_ne_zero h)).trans_eq (sym _ _)))
  simp [value, score, hf, hr] at H

private lemma partner {φ : F ι →* F ι} (hn : ¬ IsCyclic φ.range) {g : F ι} (hg : g ≠ 1) :
    ∃ i, ¬Commute (φ (.of i)) g := by
  by_contra! h
  have := IsFreeGroup.isCyclic_centralizer hg
  apply hn
  apply Subgroup.isCyclic_of_le (H' := Subgroup.centralizer {g})
  rintro _ ⟨w, rfl⟩
  rw [Subgroup.mem_centralizer_singleton_iff]
  change Commute (φ w) g
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i => exact h i
  | inv_of i ih => rw [map_inv]; exact ih.inv_left
  | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb

private lemma nontrivial_image {φ : F ι →* F ι} (hn : ¬ IsCyclic φ.range) :
    ∃ i, φ (.of i) ≠ 1 := by
  by_contra! h
  have he : φ = 1 := FreeGroup.ext_hom _ _ h
  rw [he, MonoidHom.range_one] at hn
  exact hn inferInstance

private def first (ι : Type) [Fintype ι] : F ι :=
  anchor ((Finset.univ : Finset (ι × ι)).toList.map fun ij =>
    ⁅FreeGroup.of ij.1 ^ 8, FreeGroup.of ij.2 ^ 8⁆) 1

private lemma controls [Fintype ι] {φ : F ι →* F ι} (hn : ¬ IsCyclic φ.range) :
    0 < len (φ (first ι)) ∧ ∃ p, ∀ i, m p (φ (.of i)) ≤ 4 * len (φ (first ι)) := by
  classical
  let x := fun i => φ (.of i)
  let c := fun ij : ι × ι => ⁅x ij.1 ^ 8, x ij.2 ^ 8⁆
  let gs := Finset.univ.toList.map c
  have he : φ (first ι) = anchor gs 1 := by
    simp only [first, anchor_map, List.map_map, Function.comp_def, map_commutatorElement, map_pow,
      gs, c, x]
  obtain ⟨i, hi⟩ := nontrivial_image hn
  obtain ⟨j, hj⟩ := partner hn hi
  have hi' : 0 < len (c (i, j)) := (positive hi).trans_le (comm_lower (fun e => hj e.symm))
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.univ : Finset (ι × ι))
    (fun k => len (c k)) ⟨(i, j), by simp⟩
  have hpos := hi'.trans_le (hk (i, j) (by simp))
  have hle : len (c k) ≤ len (φ (first ι)) := by
    rw [he]
    apply anchor_length (List.mem_map.mpr ⟨k, by simp, rfl⟩) (mt len_zero.mpr hpos.ne')
      ⟨_, _, rfl⟩
    intro y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
    exact hk a (by simp)
  have hall : ∀ i j, len ⁅x i ^ 8, x j ^ 8⁆ ≤ len (φ (first ι)) :=
    fun i j => (hk (i, j) (by simp)).trans hle
  refine ⟨hpos.trans_le hle, center x (hpos.trans_le hle) hall fun a => ?_⟩
  by_cases ha : x a = 1
  · rw [len_zero.mpr ha]; omega
  obtain ⟨b, hb⟩ := partner hn ha
  exact (comm_lower (fun e => hb e.symm)).trans (hall a b)

private lemma word_bound (w : F ι) : ∃ K : ℕ, ∀ (φ : F ι →* F ι) (p : F ι) (D : ℕ),
    (∀ i, m p (φ (.of i)) ≤ 4 * D) → m p (φ w) ≤ K * D := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨0, by simp⟩
  | of i => exact ⟨4, fun _ _ _ h => h i⟩
  | inv_of i ih =>
    obtain ⟨K, h⟩ := ih
    exact ⟨K, fun φ p D hh => by rw [map_inv, m_inv]; exact h φ p D hh⟩
  | mul a b ha hb =>
    obtain ⟨A, hA⟩ := ha
    obtain ⟨B, hB⟩ := hb
    refine ⟨A + B, fun φ p D h => ?_⟩
    rw [map_mul, add_mul]
    exact (m_mul ..).trans (Nat.add_le_add (hA φ p D h) (hB φ p D h))

/-! ### Reading long blocks -/

-- The paths from p to the two images have at least r initial edges in common.
private def Share (p a b : F ι) (r : ℕ) :=
  2 * r + d (a * p) (b * p) ≤ m p a + m p b

private lemma Share.swap {p a b : F ι} {r : ℕ} (h : Share p a b r) : Share p b a r := by
  unfold Share at *
  rw [sym, add_comm (m p b)]
  exact h

private lemma Share.trans {p a b c : F ι} {r : ℕ} (h : Share p a b r) (h' : Share p b c r) :
    Share p a c r := by
  have he := four p (b * p) (a * p) (c * p)
  rw [sym (b * p) (a * p)] at he
  unfold Share m at *
  omega

private lemma Share.weaken {p a b : F ι} {r s : ℕ} (h : Share p a b r) (hs : s ≤ r) :
    Share p a b s := by unfold Share at *; omega

private lemma Share.le {p a b : F ι} {r : ℕ} (h : Share p a b r) : r ≤ m p b := by
  have := tri p (b * p) (a * p)
  rw [sym (b * p)] at this
  unfold Share m at *
  omega

private structure Run (p : F ι) (B D : ℕ) (g w : F ι) : Prop where
  period : len g = D
  bound : m p g ≤ B
  starts : ∃ k : ℕ, 0 < k ∧ 4 * (B + D) ≤ m p (g ^ k) ∧ Share p (g ^ k) w (2 * (B + D))

private lemma Run.long {p g w : F ι} {B D : ℕ} (h : Run p B D g w) : 2 * (B + D) ≤ m p w := by
  obtain ⟨_, _, _, hs⟩ := h.starts
  exact hs.le

private lemma Run.same {p g h w : F ι} {B D : ℕ} (a : Run p B D g w) (b : Run p B D h w) :
    g = h := by
  obtain ⟨k, hk, h1, h2⟩ := a.starts
  obtain ⟨l, hl, h3, h4⟩ := b.starts
  by_contra ne
  exact (different hk hl a.period b.period a.bound b.bound (by omega) (by omega) ne).not_ge
    ((h2.trans h4.swap).weaken (by omega))

private lemma prepend {p g w : F ι} {B D k : ℕ} (hD : len g = D) (hb : m p g ≤ B)
    (hk : 0 < k) (hL : 4 * (B + D) ≤ k * D)
    (hw : w = 1 ∨ ∃ h, g⁻¹ ≠ h ∧ Run p B D h w) : Run p B D g (g ^ k * w) := by
  have hm := power_lower p g k
  rw [hD] at hm
  refine ⟨hD, hb, k, hk, hL.trans hm, ?_⟩
  rcases hw with rfl | ⟨h, ne, h'⟩
  · unfold Share
    rw [mul_one, self]
    omega
  obtain ⟨l, hl, h1, h2⟩ := h'.starts
  have hn : ¬Share p ((g⁻¹) ^ k) w (B + D) := by
    intro h3
    exact (different hk hl (by rw [len_inv, hD]) h'.period (by rw [m_inv]; exact hb)
      h'.bound (by rw [inv_pow, m_inv]; omega) (by omega) ne).not_ge
        (h3.trans (h2.swap.weaken (by omega)))
  unfold Share at *
  rw [inv_pow, swap, m_inv, ← mul_assoc, ← m] at hn
  rw [mul_assoc, left, ← m]
  omega

-- The interval between two minimizing vertices lies along one of the two directions of P.
-- Compare the two long translates of the interval, rather than choosing origins on a line.
private lemma direction {p q P : F ι} (hp : m p P = len P) (hq : m q P = len P)
    (hP : 0 < len P) (r : ℕ) :
    ∃ (g : F ι) (k : ℕ), (g = P ∨ g = P⁻¹) ∧ 0 < k ∧ r ≤ m p (g ^ k) ∧
      m p (g ^ k) = d p q + d q (g ^ k * p) := by
  let k := d p q + r + 1
  have hk : 0 < k := by unfold k; omega
  have hL : d p q + r < k * len P := Nat.le_mul_of_pos_right k hP
  let a := P ^ k
  have ha : d p (a * p) = k * len P := power_axis hp k
  have hb : d q (a * q) = k * len P := power_axis hq k
  have hi : d p (a⁻¹ * p) = k * len P := (m_inv p a).trans ha
  have h2 : d (a⁻¹ * p) (a * p) = k * len P + k * len P := by
    rw [swap, ← mul_assoc, ← m, show a * a = P ^ (k + k) from (pow_add P k k).symm,
      power_axis hp, Nat.add_mul]
  have h1 := four p (a * q) q (a * p)
  rw [left, sym q p, sym (a * q) q] at h1
  have h3 := four p q (a⁻¹ * p) (a * p)
  rw [sym q (a⁻¹ * p), swap a p q] at h3
  have := tri p q (a * p)
  have := tri p q (a⁻¹ * p)
  rw [sym q (a⁻¹ * p), swap] at this
  by_cases h : d p (a * p) = d p q + d q (a * p)
  · exact ⟨P, k, .inl rfl, hk, by rw [power_axis hp]; omega, h⟩
  refine ⟨P⁻¹, k, .inr rfl, hk, by rw [inv_pow, m_inv, power_axis hp]; omega, ?_⟩
  rw [inv_pow, m, sym q, swap]
  change d p (a⁻¹ * p) = d p q + d p (a * q)
  omega

private lemma departs {p q P g w : F ι} {B : ℕ} (hp : m p P = len P) (hq : m q P = len P)
    (hP : 0 < len P) (hne : g ≠ P) (hi : g ≠ P⁻¹) (hr : Run p B (len P) g w) :
    m p w + d p q < 2 * (B + len P) + d q (w * p) := by
  obtain ⟨a, k, he, hk, hL, hdir⟩ := direction hp hq hP (2 * (B + len P))
  by_contra! hn
  have ha : len a = len P := by rcases he with rfl | rfl <;> simp
  have hb : m p a ≤ B := by
    have := hr.bound
    have := hr.period
    have := lower p g
    rcases he with rfl | rfl
    · omega
    · rw [m_inv]; omega
  have hs : Share p (a ^ k) w (B + len P) := by
    unfold Share
    have := tri (a ^ k * p) q (w * p)
    rw [sym (a ^ k * p) q] at this
    omega
  obtain ⟨l, hl, h1, h2⟩ := hr.starts
  have ne : g ≠ a := fun e => he.elim (fun f => hne (e.trans f)) (fun f => hi (e.trans f))
  exact (different hl hk hr.period ha hr.bound hb (by omega) hL ne).not_ge
    ((h2.weaken (by omega)).trans hs.swap)

-- Both initial segments leave the common axis quickly. Applying the four-point inequality
-- to p, q, w * p and w * q bounds the distance along the axis between the two origins.
private lemma align {p q P g h w : F ι} {B : ℕ} (hp : m p P = len P) (hq : m q P = len P)
    (hP : 0 < len P) (hg : g ≠ P) (hgi : g ≠ P⁻¹) (hh : h ≠ P) (hhi : h ≠ P⁻¹)
    (a : Run p B (len P) g w) (b : Run q B (len P) h w) : d p q ≤ 2 * (B + len P) := by
  have e := four p (w * q) q (w * p)
  rw [left, sym q p, sym (w * q) q, ← m, ← m] at e
  have h1 := departs hp hq hP hg hgi a
  have h2 := departs hq hp hP hh hhi b
  rw [sym q p] at h2
  have := a.long
  have := b.long
  omega

/-! ### The second word -/

-- The exponent records the position from the right, including entries that disappear.
private def record (P : F ι) (N : ℕ) : List (F ι) → F ι
  | [] => 1
  | g :: gs => g ^ (N * (gs.length + 1)) * ((P⁻¹) ^ (N * (gs.length + 1)) * record P N gs)

private lemma record_map (φ : F ι →* F ι) (P : F ι) (N : ℕ) (gs : List (F ι)) :
    φ (record P N gs) = record (φ P) N (gs.map φ) := by
  induction gs with
  | nil => exact map_one φ
  | cons g gs ih =>
    simp only [record, map_mul, map_pow, map_inv, ih, List.map_cons, List.length_map]

private lemma skip (P : F ι) (N : ℕ) (gs : List (F ι)) :
    record P N (P :: gs) = record P N gs := by rw [record, inv_pow, mul_inv_cancel_left]

private structure Scale (p P : F ι) (B N : ℕ) : Prop where
  pos : 0 < len P
  base : m p P = len P
  bound : len P ≤ B
  big : 4 * (B + len P) ≤ N * len P

private def Good (p P : F ι) (B : ℕ) (gs : List (F ι)) :=
  ∀ g ∈ gs, len g = len P ∧ m p g ≤ B ∧ g ≠ P⁻¹

private lemma Good.tail {p P g : F ι} {B : ℕ} {gs : List (F ι)} (h : Good p P B (g :: gs)) :
    Good p P B gs := fun x hx => h x (List.mem_cons_of_mem _ hx)

private structure Lead (p P : F ι) (B N : ℕ) (g : F ι) (i : ℕ) (w : F ι) : Prop where
  diff : g ≠ P
  inv : g ≠ P⁻¹
  run : Run p B (len P) g w
  rest : ∃ v, w = g ^ (N * i) * v ∧ Run p B (len P) P⁻¹ v

private lemma Scale.push {p P g w : F ι} {B N i : ℕ} (s : Scale p P B N)
    (hg : len g = len P) (hb : m p g ≤ B) (hi : 0 < i)
    (hw : w = 1 ∨ ∃ h, g⁻¹ ≠ h ∧ Run p B (len P) h w) :
    Run p B (len P) g (g ^ (N * i) * w) := by
  have hN : 0 < N := by
    have := s.pos
    have H := s.big
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, zero_mul] at H
    omega
  exact prepend hg hb (Nat.mul_pos hN hi)
    (s.big.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right N hi))) hw

private lemma Lead.ne_one {p P g w : F ι} {B N i : ℕ} (s : Scale p P B N)
    (h : Lead p P B N g i w) : w ≠ 1 := by
  intro e
  have h1 := h.run.long
  rw [e, m_one] at h1
  have := s.pos
  omega

private lemma Lead.index {p P g h w : F ι} {B N i j : ℕ} (s : Scale p P B N)
    (a : Lead p P B N g i w) (b : Lead p P B N h j w) : j ≤ i := by
  have eq := a.run.same b.run
  subst h
  by_contra! lt
  obtain ⟨x, hx, ax⟩ := a.rest
  obtain ⟨y, hy, by'⟩ := b.rest
  have e := hx.symm.trans hy
  have hj : j = i + (j - i) := by omega
  rw [hj, Nat.mul_add, pow_add, mul_assoc] at e
  have hc := mul_left_cancel e
  subst x
  have r := s.push a.run.period a.run.bound (Nat.sub_pos_of_lt lt)
    (.inr ⟨P⁻¹, fun hh => a.diff (inv_injective hh), by'⟩)
  exact a.inv (r.same ax)

private def Report (p P : F ι) (B N : ℕ) (gs : List (F ι)) : Prop :=
  (record P N gs = 1 ∧ ∀ g ∈ gs, g = P) ∨
    ∃ g i, i ≤ gs.length ∧ Lead p P B N g i (record P N gs)

private lemma leading {p P g : F ι} {B N : ℕ} {gs : List (F ι)} (s : Scale p P B N)
    (h : Good p P B (g :: gs)) (hne : g ≠ P) (hs : Report p P B N gs) :
    Lead p P B N g (gs.length + 1) (record P N (g :: gs)) := by
  obtain ⟨hg, hb, hi⟩ := h g (by simp)
  have tail : record P N gs = 1 ∨ ∃ a, (P⁻¹)⁻¹ ≠ a ∧ Run p B (len P) a (record P N gs) := by
    rcases hs with h1 | ⟨a, i, _, ha⟩
    · exact .inl h1.1
    · exact .inr ⟨a, by rw [inv_inv]; exact Ne.symm ha.diff, ha.run⟩
  have r := s.push (len_inv P) ((m_inv p P).trans_le (s.base.trans_le s.bound))
    (Nat.succ_pos gs.length) tail
  rw [record]
  exact ⟨hne, hi, s.push hg hb (Nat.succ_pos gs.length)
    (.inr ⟨_, fun e => hne (inv_injective e), r⟩), _, rfl, r⟩

private lemma report {p P : F ι} {B N : ℕ} {gs : List (F ι)} (s : Scale p P B N)
    (h : Good p P B gs) : Report p P B N gs := by
  induction gs with
  | nil => exact .inl ⟨rfl, by simp⟩
  | cons g gs ih =>
    by_cases hg : g = P
    · subst g
      unfold Report
      rw [skip]
      rcases ih h.tail with ⟨he, ha⟩ | ⟨a, i, hi, hl⟩
      · exact .inl ⟨he, by simpa using ha⟩
      · exact .inr ⟨a, i, hi.trans (by simp), hl⟩
    · exact .inr ⟨g, gs.length + 1, le_rfl, leading s h hg (ih h.tail)⟩

private lemma forced {p P g : F ι} {B N : ℕ} {gs : List (F ι)} (s : Scale p P B N)
    (h : Good p P B gs) {i : ℕ} (a : Lead p P B N g i (record P N gs)) : i ≤ gs.length := by
  rcases report s h with he | ⟨b, j, hj, hb⟩
  · exact (a.ne_one s he.1).elim
  · exact (hb.index s a).trans hj

private lemma decode {p P : F ι} {B N : ℕ} {gs hs : List (F ι)} (s : Scale p P B N)
    (a : Good p P B gs) (b : Good p P B hs) (hl : gs.length = hs.length)
    (he : record P N gs = record P N hs) : gs = hs := by
  induction gs generalizing hs with
  | nil => simpa using hl.symm
  | cons g gs ih =>
    cases hs with
    | nil => simp at hl
    | cons h hs =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      have eq : g = h := by
        by_cases hg : g = P
        · subst g
          by_contra hn
          have H := leading s b (Ne.symm hn) (report s b.tail)
          rw [← he, skip] at H
          have := forced s a.tail H
          omega
        have A := leading s a hg (report s a.tail)
        rw [he] at A
        by_cases hh : h = P
        · subst h
          rw [skip] at A
          have := forced s b.tail A
          omega
        exact A.run.same (leading s b hh (report s b.tail)).run
      subst h
      simp only [record, hl] at he
      exact congrArg (List.cons g) (ih a.tail b.tail hl (mul_left_cancel (mul_left_cancel he)))

private lemma decode_two {p q P : F ι} {B N : ℕ} {gs hs : List (F ι)}
    (s : Scale p P B N) (t : Scale q P B N) (hN : 20 * (B + len P) ≤ N * len P)
    (a : Good p P B gs) (b : Good q P B hs) (ag : ∃ g ∈ gs, g ≠ P) (bh : ∃ h ∈ hs, h ≠ P)
    (hl : gs.length = hs.length) (he : record P N gs = record P N hs) : gs = hs := by
  obtain ⟨g, i, _, A⟩ := (report s a).resolve_left fun h => by
    obtain ⟨x, hx, hn⟩ := ag
    exact hn (h.2 x hx)
  obtain ⟨h, j, _, H⟩ := (report t b).resolve_left fun h => by
    obtain ⟨x, hx, hn⟩ := bh
    exact hn (h.2 x hx)
  rw [he] at A
  have hdist := align s.base t.base s.pos A.diff A.inv H.diff H.inv A.run H.run
  let B' := B + 4 * (B + len P)
  have hB : B ≤ B' := Nat.le_add_right ..
  have s' : Scale p P B' N := ⟨s.pos, s.base, s.bound.trans hB, by unfold B'; omega⟩
  apply decode s' _ _ hl he
  · intro g hg
    obtain ⟨e, h, i⟩ := a g hg
    exact ⟨e, h.trans hB, i⟩
  · intro g hg
    obtain ⟨e, h, i⟩ := b g hg
    exact ⟨e, by have := m_change p q g; unfold B'; omega, i⟩

/-! ### Recovering the generators -/

private def probes (ι : Type) [Fintype ι] : List (F ι) :=
  (Finset.univ : Finset ι).toList.map FreeGroup.of ++
    (Finset.univ : Finset (ι × ι)).toList.map fun ij => FreeGroup.of ij.1 * FreeGroup.of ij.2

private lemma probe_single [Fintype ι] (i : ι) : FreeGroup.of i ∈ probes ι :=
  List.mem_append_left _ (List.mem_map.mpr ⟨i, by simp, rfl⟩)

private lemma probe_pair [Fintype ι] (i j : ι) : FreeGroup.of i * FreeGroup.of j ∈ probes ι :=
  List.mem_append_right _ (List.mem_map.mpr ⟨(i, j), by simp, rfl⟩)

private def labels [Fintype ι] (P : F ι) (φ : F ι →* F ι) :=
  (probes ι).map fun w => φ w * P * (φ w)⁻¹

private lemma active [Fintype ι] {φ : F ι →* F ι} {P : F ι} (hn : ¬ IsCyclic φ.range)
    (hP : 0 < len P) : ∃ g ∈ labels P φ, g ≠ P := by
  obtain ⟨i, hi⟩ := partner hn (mt len_zero.mpr hP.ne')
  exact ⟨_, List.mem_map.mpr ⟨_, probe_single i, rfl⟩, fun e => hi (mul_inv_eq_iff_eq_mul.mp e)⟩

private lemma good_labels [Fintype ι] {φ : F ι →* F ι} {P p : F ι} {r : ℕ}
    (hP : 0 < len P) (hp : m p P = len P) (h : ∀ i, m p (φ (.of i)) ≤ r) :
    Good p P (len P + 4 * r) (labels P φ) := by
  intro g hg
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
  have hw' : m p (φ w) ≤ 2 * r := by
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
      exact (h i).trans (by omega)
    · obtain ⟨⟨i, j⟩, _, rfl⟩ := List.mem_map.mp hw
      rw [map_mul]
      exact (m_mul ..).trans ((Nat.add_le_add (h i) (h j)).trans_eq (two_mul r).symm)
  refine ⟨len_conj _ _, ?_, no_reverse (mt len_zero.mpr hP.ne') _⟩
  have := m_mul p (φ w) P
  have hh := m_mul p (φ w * P) (φ w)⁻¹
  rw [m_inv] at hh
  omega

private lemma prepare [Fintype ι] {φ : F ι →* F ι} (hn : ¬ IsCyclic φ.range) {K : ℕ}
    (hK : ∀ (p : F ι) (D : ℕ), (∀ i, m p (φ (.of i)) ≤ 4 * D) → m p (φ (first ι)) ≤ K * D)
    {P : F ι} (he : φ (first ι) = P) :
    0 < len P ∧ ∃ p, m p P = len P ∧ Good p P (len P + 4 * ((4 + K) * len P)) (labels P φ) := by
  obtain ⟨hP, o, ho⟩ := controls hn
  rw [he] at hP ho
  have hm := hK o _ ho
  rw [he] at hm
  obtain ⟨p, h1, h2⟩ := middle (p := o) (mt len_zero.mpr hP.ne')
  have hn' : m o (P ^ 2) = m o P + len P := by simpa using power o P 1
  have hp : m p P = len P := by omega
  refine ⟨hP, p, hp, good_labels hP hp fun i => ?_⟩
  have := ho i
  have hb := m_change p o (φ (.of i))
  rw [sym p o] at hb
  rw [add_mul]
  omega

private lemma len_zpow (x : F ι) (i : ℤ) : len (x ^ i) = i.natAbs * len x := by
  have h (n : ℕ) : len (x ^ n) = n * len x :=
    le_antisymm ((lower (foot x) _).trans_eq (power_axis (realizes x) n))
      (power_lower (foot (x ^ n)) x n)
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i <;> simp [h]

private lemma same_or_inverse {x y : F ι} (h : Commute x y) (e : len x = len y) :
    x = y ∨ x = y⁻¹ := by
  obtain ⟨z, i, j, rfl, rfl⟩ := IsFreeGroup.commute_iff_exists_zpow.mp h
  by_cases hz : z = 1
  · simp [hz]
  rw [len_zpow, len_zpow] at e
  rcases Int.natAbs_eq_natAbs_iff.mp (Nat.eq_of_mul_eq_mul_right (positive hz) e) with h | h
  · exact .inl (by rw [h])
  · exact .inr (by rw [h, zpow_neg])

private lemma ratio {a b g : F ι} (e : a * g * a⁻¹ = b * g * b⁻¹) : Commute (b⁻¹ * a) g := by
  rw [commute_iff_eq, ← mul_inv_eq_iff_eq_mul]
  calc
    _ = b⁻¹ * (a * g * a⁻¹) * b := by group
    _ = g := by rw [e]; group

private lemma recover [Fintype ι] {φ ψ : F ι →* F ι} {P : F ι} (hn : ¬ IsCyclic φ.range)
    (hP : 0 < len P) (he : labels P φ = labels P ψ) : φ = ψ := by
  have ne := mt len_zero.mpr hP.ne'
  obtain ⟨j, hj⟩ := partner hn ne
  have eq : ∀ w ∈ probes ι, φ w * P * (φ w)⁻¹ = ψ w * P * (ψ w)⁻¹ := List.map_inj_left.mp he
  let A := φ (.of j) * P * (φ (.of j))⁻¹
  have ha : ¬ Commute A P := by
    intro h
    rcases same_or_inverse h (len_conj _ _) with e | e
    · exact hj (mul_inv_eq_iff_eq_mul.mp e)
    · exact no_reverse ne _ e
  apply FreeGroup.ext_hom
  intro i
  have hc := ratio (eq _ (probe_single i))
  have hd : Commute ((ψ (.of i))⁻¹ * φ (.of i)) A := by
    apply ratio
    calc
      _ = φ (.of i * .of j) * P * (φ (.of i * .of j))⁻¹ := by
        unfold A
        rw [map_mul]; group
      _ = ψ (.of i * .of j) * P * (ψ (.of i * .of j))⁻¹ := eq _ (probe_pair i j)
      _ = _ := by unfold A; rw [eq _ (probe_single j), map_mul]; group
  by_contra h
  exact ha (IsFreeGroup.commute_trans hd.symm hc (mt inv_mul_eq_one.mp (Ne.symm h)))

private lemma determining [Finite ι] : DeterminedByTwoElements (F ι) := by
  let _ := Fintype.ofFinite ι
  obtain ⟨K, hK⟩ := word_bound (first ι)
  let N := 20 * (2 + 4 * (4 + K))
  let words := (probes ι).map fun w => w * first ι * w⁻¹
  refine ⟨first ι, record (first ι) N words, ?_⟩
  intro φ ψ hφ hψ he hr
  let P := φ (first ι)
  obtain ⟨hP, p, hp, a⟩ := prepare hφ (hK φ) (show φ (first ι) = P from rfl)
  obtain ⟨_, q, hq, b⟩ := prepare hψ (hK ψ) he.symm
  let B := len P + 4 * ((4 + K) * len P)
  have bound : len P ≤ B := Nat.le_add_right ..
  have big : 20 * (B + len P) ≤ N * len P := by
    unfold N B
    rw [Nat.mul_assoc, Nat.add_mul 2, Nat.mul_assoc 4]
    omega
  have hbig : 4 * (B + len P) ≤ N * len P := by omega
  have e : record P N (labels P φ) = record P N (labels P ψ) := by
    simpa only [words, record_map, List.map_map, Function.comp_def, map_mul, map_inv,
      ← he, labels, P] using hr
  apply recover hφ hP
  exact decode_two ⟨hP, hp, bound, hbig⟩ ⟨hP, hq, bound, hbig⟩ big a b (active hφ hP)
    (active hψ hP) (by simp [labels]) e

end

@[expose] public section

/-- **Shpil'rain's two-element problem for free groups (Kourovka 13.66(a)).** For every natural
number $n$, the free group $F_n$ of rank $n$ contains two elements $g$ and $h$ such that any two
endomorphisms of $F_n$ whose images are not cyclic subgroups and which agree at $g$ and at $h$
are equal; that is, $F_n$ has its endomorphisms with non-cyclic images determined by two
elements. -/
def freeGroupEndomorphismsDeterminedByTwoElements : Prop :=
  ∀ n : ℕ, DeterminedByTwoElements (FreeGroup (Fin n))

/--
**Endomorphisms of free groups with non-cyclic images are determined by two elements.** For every
natural number $n$, the free group $F_n$ of rank $n$ contains two elements $g$ and $h$ such that
any two endomorphisms $\varphi, \psi$ of $F_n$ whose images are not cyclic subgroups and which
satisfy $\varphi(g) = \psi(g)$ and $\varphi(h) = \psi(h)$ are equal.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group
Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems,
Problem 13.66 (V. E. Shpil'rain); resolution: (a) D. Lee, J. Algebra 247 (2002), no. 2, 509-540; (b)
E. I. Timoshenko, Math. Notes 62 (1998), no. 5-6, 767-770.
Part (a) holds for every finite rank, whereas part (b) fails for some finite rank.
-/
public theorem freeGroupEndomorphismsDeterminedByTwoElements_holds :
    freeGroupEndomorphismsDeterminedByTwoElements := fun _ => determining

end

end MathlibExt.GroupTheory.EndomorphismsDeterminedByTwoElementsKourovka13Problem66Wanted
