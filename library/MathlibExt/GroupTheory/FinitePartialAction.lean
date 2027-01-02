/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Data.Finsupp.SMul
import Mathlib.Tactic.Module

/-!
# Finite partial linear actions

A stage specifies four linear maps on subspaces, with all endpoints supported below a common
bound. Signed letters read a graph in either direction. We exclude even doubly infinite reduced
paths away from zero. Attaching leaves preserves this condition and lets a single seed generate
any prescribed vector by addition and the specified maps.
-/

@[expose] public section

noncomputable section

namespace FreeLinearAction

/-- The coefficient field, chosen so that every polynomial splits. -/
abbrev K := AlgebraicClosure ℚ

/-- The ambient space of the finite stages. -/
abbrev V := ℕ →₀ K

/-- Four generators with signs. -/
abbrev Letter := Fin 4 × Bool

/-- Reverse a letter. -/
def rev (a : Letter) : Letter := (a.1, !a.2)

/-- Reversing a signed letter twice restores its sign. -/
@[simp] theorem rev_rev (a : Letter) : rev (rev a) = a := by simp [rev]

/-- No signed letter equals its reverse. -/
@[simp] theorem rev_ne (a : Letter) : rev a ≠ a := by
  rintro h
  have := congrArg Prod.snd h
  simp [rev] at this

/-- A family of signed graphs. -/
abbrev Graph := Letter → V → V → Prop

/-- A path reads successive letters from left to right. -/
def Path (E : Graph) : List Letter → V → V → Prop
  | [], x, y => x = y
  | a :: l, x, y => ∃ z, E a x z ∧ Path E l z y

/-- Graphs of partial linear maps, including the inverse maps. -/
structure Linear (E : Graph) : Prop where
  zero (a) : E a 0 0
  flip {a x y} : E a x y → E (rev a) y x
  add {a x y u v} : E a x y → E a u v → E a (x + u) (y + v)
  smul {a x y} (c : K) : E a x y → E a (c • x) (c • y)
  ker {a y} : E a 0 y → y = 0

variable {E D : Graph} {a : Letter} {x y z : V} {N : ℕ}

/-- Two edges of the same letter can be subtracted endpoint by endpoint. -/
theorem Linear.sub (h : Linear E) (h₁ : E a x y) {u v} (h₂ : E a u v) :
    E a (x - u) (y - v) := by
  simpa [sub_eq_add_neg] using h.add h₁ (h.smul (-1) h₂)

/-- Each signed graph is single-valued on its domain. -/
theorem Linear.unique (h : Linear E) (h₁ : E a x y) (h₂ : E a x z) : y = z :=
  sub_eq_zero.mp (h.ker (by simpa using h.sub h₁ h₂ : E a 0 (y - z)))

/-- Support below a coordinate bound. -/
def Below (N : ℕ) (x : V) := ∀ i, N ≤ i → x i = 0

/-- A larger support bound still suffices. -/
theorem Below.mono (h : Below N x) {M} (hm : N ≤ M) : Below M x :=
  fun i hi => h i (hm.trans hi)

/-- Addition preserves a common support bound. -/
theorem Below.add (h : Below N x) (g : Below N y) : Below N (x + y) :=
  fun i hi => by simp [h i hi, g i hi]

/-- Subtraction preserves a common support bound. -/
theorem Below.sub (h : Below N x) (g : Below N y) : Below N (x - y) :=
  fun i hi => by simp [h i hi, g i hi]

/-- Scaling a vector cannot increase its support. -/
theorem Below.smul (h : Below N x) (c : K) : Below N (c • x) :=
  fun i hi => by simp [h i hi]

/-- Every finitely supported vector has a coordinate bound. -/
theorem exists_below (x : V) : ∃ N, Below N x := by
  obtain ⟨N, h⟩ := x.support.exists_nat_subset_range
  exact ⟨N, fun i hi => by
    by_contra hn
    exact hi.not_gt (Finset.mem_range.mp (h (Finsupp.mem_support_iff.mpr hn)))⟩

/-- Every source vector of an edge in `E` vanishes at all indices at least `N`. -/
def Bounded (E : Graph) (N : ℕ) := ∀ ⦃a x y⦄, E a x y → Below N x

/-- No two consecutive letters cancel. -/
def Reduced (b : ℤ → Letter) := ∀ t, b (t + 1) ≠ rev (b t)

/-- The only two-sided reduced trajectories are zero. -/
def Free (E : Graph) := ∀ (b : ℤ → Letter) (u : ℤ → V), Reduced b →
  (∀ t, E (b t) (u t) (u (t + 1))) → ∀ t, u t = 0

/-- A finite stage, before specifying a generating vector. -/
structure Stage (E : Graph) : Prop extends Linear E where
  bounded : ∃ N, Bounded E N
  free : Free E

/-- Find a bound for both a stage and an extra vector. -/
theorem Stage.enlarge (h : Stage E) (x : V) : ∃ N, Bounded E N ∧ Below N x := by
  obtain ⟨N, hn⟩ := h.bounded
  obtain ⟨M, hm⟩ := exists_below x
  exact ⟨max N M, fun _ _ _ e => (hn e).mono (le_max_left ..), hm.mono (le_max_right ..)⟩

/-- The seed used for additive generation. -/
def seed : V := Finsupp.single 0 1

/-- Closure under signed edges, without any closure under field scalars. -/
def Stable (E : Graph) (U : AddSubgroup V) := ∀ ⦃a x y⦄, E a x y → x ∈ U → y ∈ U

/-- Vectors obtainable from the seed by the partial action and additive group operations. -/
def Generated (E : Graph) (x : V) := ∀ U : AddSubgroup V, seed ∈ U → Stable E U → x ∈ U

/-- Every extension still generates the vectors already obtained. -/
theorem Generated.mono (h : Generated E x) (le : E ≤ D) : Generated D x :=
  fun U hs hu => h U hs fun a u v e => hu (le a u v e)

/-- A generated vector missing from three distinct positive domains. -/
def Reserve (E : Graph) := ∃ r, Generated E r ∧ ∃ i j k : Fin 4,
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ l, l = i ∨ l = j ∨ l = k → ∀ y, ¬E (l, true) r y

/-- The starting graphs contain only the zero pairs. -/
theorem initial : ∃ E, Stage E ∧ Reserve E := by
  refine ⟨fun _ x y => x = 0 ∧ y = 0, ⟨⟨fun _ => ⟨rfl, rfl⟩, fun h => h.symm,
    ?_, ?_, fun h => h.2⟩, ⟨0, ?_⟩, fun _ _ _ h t => (h t).1⟩,
    seed, fun _ h _ => h, 0, 1, 2, by decide, by decide, by decide, ?_⟩
  · rintro _ _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    simp
  · rintro _ _ _ c ⟨rfl, rfl⟩
    simp
  · rintro _ _ _ ⟨rfl, _⟩ i _
    rfl
  · intro _ _ _ h
    have := congrArg (fun v : V => v 0) h.1
    simp [seed] at this

section Leaves

variable {r : V} {P : Letter → Prop} {f : Letter → V}

-- Add r ↦ f a for a in P, and the reverse edges. The two coefficients refer to the two
-- orientations, so swapping source and target just exchanges the coefficients.
private def fan (E : Graph) (r : V) (P : Letter → Prop) (f : Letter → V) : Graph :=
  fun a x y => ∃ c d : K, (c ≠ 0 → P a) ∧ (d ≠ 0 → P (rev a)) ∧
    E a (x - (c • r + d • f (rev a))) (y - (d • r + c • f a))

private theorem le_fan : E ≤ fan E r P f := by
  intro a x y h
  exact ⟨0, 0, by simp, by simp, by simpa⟩

private theorem fan_edge (h : Linear E) (ha : P a) : fan E r P f a r (f a) :=
  ⟨1, 0, fun _ => ha, by simp, by simpa using h.zero a⟩

private theorem fan_flip (h : Linear E) (e : fan E r P f a x y) :
    fan E r P f (rev a) y x := by
  obtain ⟨c, d, hc, hd, he⟩ := e
  exact ⟨d, c, hd, by simpa, by simpa using h.flip he⟩

private theorem fan_add (h : Linear E) (e : fan E r P f a x y) {u v}
    (g : fan E r P f a u v) : fan E r P f a (x + u) (y + v) := by
  obtain ⟨c, d, hc, hd, he⟩ := e
  obtain ⟨i, j, hi, hj, hg⟩ := g
  refine ⟨c + i, d + j, ?_, ?_, ?_⟩
  · exact fun hn => by by_contra hp; simp [not_not.mp (mt hc hp), not_not.mp (mt hi hp)] at hn
  · exact fun hn => by by_contra hp; simp [not_not.mp (mt hd hp), not_not.mp (mt hj hp)] at hn
  · convert h.add he hg using 1 <;> module

private theorem fan_smul (h : Linear E) (t : K) (e : fan E r P f a x y) :
    fan E r P f a (t • x) (t • y) := by
  obtain ⟨c, d, hc, hd, he⟩ := e
  refine ⟨t * c, t * d, fun hn => hc (right_ne_zero_of_mul hn),
    fun hn => hd (right_ne_zero_of_mul hn), ?_⟩
  simpa only [smul_sub, smul_add, smul_smul] using h.smul t he

private structure Leaves (E : Graph) (r : V) (P : Letter → Prop) (f : Letter → V)
    (N : ℕ) : Prop where
  old : Bounded E N
  root : Below N r
  missing : ∀ a, P a → ∀ y, ¬E a r y
  fresh : ∀ a, P a → ¬Below N (f a)
  separate : ∀ a b, P a → P b → ∀ c d : K, c ≠ 0 →
    (∀ i, N ≤ i → c * f a i = d * f b i) → a = b
  bound : ∀ a, Below (N + 2) (f a)

private theorem Leaves.coord (l : Leaves E r P f N) {c d : K}
    (he : E a (x - (c • r + d • f (rev a))) y) (i : ℕ) (hi : N ≤ i) :
    x i = d * f (rev a) i := by
  simpa [l.root i hi, sub_eq_zero] using l.old he i hi

private theorem Leaves.old_source (l : Leaves E r P f N) (hx : Below N x)
    {c d : K} (hd : d ≠ 0 → P (rev a)) (he : E a (x - (c • r + d • f (rev a))) y) :
    d = 0 := by
  by_contra hn
  apply l.fresh _ (hd hn)
  intro i hi
  exact (mul_eq_zero.mp ((l.coord he i hi).symm.trans (hx i hi))).resolve_left hn

private theorem Leaves.at_leaf (l : Leaves E r P f N) (hx : ¬Below N x)
    (e : fan E r P f a x y) : P (rev a) ∧
      ∃ d : K, d ≠ 0 ∧ ∀ i, N ≤ i → x i = d * f (rev a) i := by
  obtain ⟨c, d, _, hd, he⟩ := e
  have hn : d ≠ 0 := by
    rintro rfl
    exact hx fun i hi => by simp [l.coord he i hi]
  exact ⟨hd hn, d, hn, l.coord he⟩

private theorem Leaves.stage (l : Leaves E r P f N) (h : Stage E) : Stage (fan E r P f) := by
  refine ⟨⟨fun a => le_fan a _ _ (h.zero a), fun e => fan_flip h.toLinear e,
    fun e g => fan_add h.toLinear e g, fun t e => fan_smul h.toLinear t e, ?_⟩,
    ⟨N + 2, ?_⟩, ?_⟩
  · rintro a y ⟨c, d, hc, hd, he⟩
    obtain rfl := l.old_source (fun _ _ => rfl) hd he
    have hzero : c = 0 := by
      by_contra hn
      have hs := h.smul (-c)⁻¹ he
      rw [zero_smul, add_zero, zero_sub, ← neg_smul, inv_smul_smul₀ (neg_ne_zero.mpr hn)] at hs
      exact l.missing a (hc hn) _ hs
    subst c
    exact h.ker (by simpa using he : E a 0 y)
  · rintro a x y ⟨c, d, _, _, he⟩
    have hb := ((l.old he).mono (show N ≤ N + 2 by omega)).add
      (((l.root.mono (show N ≤ N + 2 by omega)).smul c).add ((l.bound (rev a)).smul d))
    simpa using hb
  · intro b u hb e
    have old (t : ℤ) : Below N (u t) := by
      by_contra hn
      obtain ⟨hp, c, hc, hc'⟩ := l.at_leaf hn (e t)
      have prev := fan_flip h.toLinear (e (t - 1))
      rw [sub_add_cancel] at prev
      obtain ⟨hq, d, _, hd'⟩ := l.at_leaf hn prev
      have he := l.separate _ _ hp hq c d hc fun i hi => (hc' i hi).symm.trans (hd' i hi)
      have := hb (t - 1)
      rw [sub_add_cancel] at this
      exact this (by simpa using congrArg rev he)
    apply h.free b u hb
    intro t
    obtain ⟨c, d, hc, hd, he⟩ := e t
    obtain rfl := l.old_source (old t) hd he
    have hf := h.flip he
    rw [← rev_rev (b t)] at hc
    have hg : E (rev (b t)) (u (t + 1) - ((0 : K) • r + c • f (rev (rev (b t)))))
        (u t - (c • r + (0 : K) • f (rev (b t)))) := by simpa using hf
    obtain rfl := l.old_source (old _) hc hg
    simpa using he

private theorem Leaves.reserve (l : Leaves E r P f N) (h : Stage E) (ha : P a)
    (hr : Generated E r) : Reserve (fan E r P f) := by
  have four : ∀ m : Fin 4, ∃ i j k : Fin 4,
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ i ≠ m ∧ j ≠ m ∧ k ≠ m := by decide
  obtain ⟨i, j, k, hij, hik, hjk, hi, hj, hk⟩ := four a.1
  refine ⟨f a, fun U hs hu => hu (fan_edge h.toLinear ha) (hr.mono le_fan U hs hu),
    i, j, k, hij, hik, hjk, ?_⟩
  intro b hb y he
  obtain ⟨hp, d, _, hd⟩ := l.at_leaf (l.fresh _ ha) he
  have heq := l.separate _ _ ha hp 1 d one_ne_zero fun n hn => by rw [one_mul, hd n hn]
  have eq : a.1 = b := congrArg Prod.fst heq
  rcases hb with rfl | rfl | rfl
  · exact hi eq.symm
  · exact hj eq.symm
  · exact hk eq.symm

/-- Attach three leaves whose sum is the requested vector. Two would be insufficient:
modulo the old space their lines would coincide. -/
theorem Stage.code (h : Stage E) (hs : Reserve E) (v : V) :
    ∃ D, E ≤ D ∧ Stage D ∧ Reserve D ∧ Generated D v := by
  obtain ⟨r, hr, i, j, k, hij, hik, hjk, hm⟩ := hs
  obtain ⟨n, hn, hv⟩ := h.enlarge v
  obtain ⟨m, hr'⟩ := exists_below r
  let N := max n m
  have hv' := hv.mono (le_max_left n m)
  let u : V := Finsupp.single N 1
  let w : V := Finsupp.single (N + 1) 1
  let P := fun a : Letter => a = (i, true) ∨ a = (j, true) ∨ a = (k, true)
  let f := fun a : Letter => if a.1 = i then u else if a.1 = j then w else v - u - w
  have hu : f (i, true) = u := by simp [f]
  have hw : f (j, true) = w := by simp [f, hij.symm]
  have ht : f (k, true) = v - u - w := by simp [f, hik.symm, hjk.symm]
  have hv₀ : v N = 0 := hv' N le_rfl
  have hv₁ : v (N + 1) = 0 := hv' (N + 1) (by omega)
  have hl : Leaves E r P f N := by
    refine ⟨fun _ _ _ e => (hn e).mono (le_max_left ..), hr'.mono (le_max_right ..),
      ?_, ?_, ?_, ?_⟩
    · rintro _ (rfl | rfl | rfl) <;> apply hm <;> simp
    · rintro a (rfl | rfl | rfl) hb <;>
        have h₀ := hb N le_rfl <;> have h₁ := hb (N + 1) (by omega) <;>
        simp [hu, hw, ht, u, w, hv₀] at h₀ h₁
    · rintro a b pa pb c d hc he
      have h₀ := he N le_rfl
      have h₁ := he (N + 1) (by omega)
      rcases pa with rfl | rfl | rfl <;> rcases pb with rfl | rfl | rfl <;>
        first | rfl | (simp [hu, hw, ht, u, w, hv₀, hv₁] at h₀ h₁; grind)
    · have bu : Below (N + 2) u := fun t ht => Finsupp.single_eq_of_ne (by omega)
      have bw : Below (N + 2) w := fun t ht => Finsupp.single_eq_of_ne (by omega)
      intro a
      dsimp [f]
      split_ifs
      · exact bu
      · exact bw
      · exact ((hv'.mono (show N ≤ N + 2 by omega)).sub bu).sub bw
  refine ⟨_, le_fan, hl.stage h, hl.reserve h (a := (i, true)) (.inl rfl) hr, ?_⟩
  intro U hseed hU
  have mem (a) (ha : P a) : f a ∈ U :=
    hU (fan_edge h.toLinear ha) (hr.mono le_fan U hseed hU)
  have h₁ := mem (i, true) (.inl rfl)
  have h₂ := mem (j, true) (.inr (.inl rfl))
  have h₃ := mem (k, true) (.inr (.inr rfl))
  rw [hu] at h₁
  rw [hw] at h₂
  rw [ht] at h₃
  simpa using U.add_mem (U.add_mem h₃ h₂) h₁

/-- Put a vector in the domain of a signed letter, preserving a reserve for future coding. -/
theorem Stage.fill (h : Stage E) (hs : Reserve E) (a : Letter) (v : V) :
    ∃ D, E ≤ D ∧ Stage D ∧ Reserve D ∧ Generated D v ∧ ∃ y, D a v y := by
  obtain ⟨D, le, hd, hr, hv⟩ := h.code hs v
  by_cases hh : ∃ y, D a v y
  · exact ⟨D, le, hd, hr, hv, hh⟩
  obtain ⟨N, hn, hb⟩ := hd.enlarge v
  let P := fun b : Letter => b = a
  let f := fun _ : Letter => (Finsupp.single N 1 : V)
  have hl : Leaves D v P f N := by
    refine ⟨hn, hb, ?_, ?_, ?_, ?_⟩
    · intro b he y e
      change b = a at he
      subst b
      exact hh ⟨y, e⟩
    · intro b _ he
      simpa [f] using he N le_rfl
    · exact fun _ _ ha hb _ _ _ _ => ha.trans hb.symm
    · exact fun _ t ht => Finsupp.single_eq_of_ne (by omega)
  exact ⟨_, le.trans le_fan, hl.stage hd, hl.reserve hd (a := a) rfl hv,
    hv.mono le_fan, _, fan_edge hd.toLinear rfl⟩

end Leaves

end FreeLinearAction
