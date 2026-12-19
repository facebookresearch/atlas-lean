/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.Combinatorics.Enumerative.PatternContainment
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# King permutations contain a nonseparable pattern

Every king permutation of length at least two contains `2413` or `3142`.
The proof finds an adjacent consecutive pair in an injective finite sequence whose values
form an interval and which avoids both patterns, by deleting a maximum and inducting on
a smaller interval block.

## References

* Dan Li and Sergey Kitaev, *King Permutations and Partially Ordered Patterns*,
  INTEGERS 26 (2026), Article A59, Theorem 2.
-/

namespace MetaMathlibExt

@[expose] public section

open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

private def AvoidFour {n : ℕ} (f : Fin n → ℕ) : Prop :=
  ∀ a b c d : Fin n, a < b → b < c → c < d →
    (f c < f a → f a < f d → f d < f b → False) ∧
    (f b < f d → f d < f a → f a < f c → False)

private def IntervalImage {n : ℕ} (f : Fin n → ℕ) (s : Finset (Fin n)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ k : ℕ, f a ≤ k → k ≤ f b → ∃ r ∈ s, f r = k

private theorem adjacent_bond {n : ℕ} (f : Fin n → ℕ) (hinj : Function.Injective f)
    (avoid : AvoidFour f) (s : Finset (Fin n)) (hs : s.Nontrivial)
    (closed : IntervalImage f s) :
    ∃ p ∈ s, ∃ q ∈ s, p < q ∧
      (∀ r ∈ s, p < r → r < q → False) ∧ (f p + 1 = f q ∨ f q + 1 = f p) := by
  classical
  revert hs closed
  refine Finset.strongInductionOn s ?_
  intro s ih hs closed
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s f hs.nonempty
  have max_lt {r : Fin n} (hr : r ∈ s) (hne : r ≠ m) : f r < f m :=
    lt_of_le_of_ne (hmax r hr) (fun h => hne (hinj h))
  let t := s.erase m
  have ht : t ⊂ s := Finset.erase_ssubset hm
  have tclosed : IntervalImage f t := by
    intro a ha b hb k hak hkb
    obtain ⟨r, hr, hfr⟩ := closed a (Finset.mem_erase.mp ha).2 b
      (Finset.mem_erase.mp hb).2 k hak hkb
    refine ⟨r, Finset.mem_erase.mpr ⟨?_, hr⟩, hfr⟩
    intro h
    subst r
    have := max_lt (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hb).1
    omega
  by_cases htn : t.Nontrivial
  · obtain ⟨p, hp, q, hq, hpq, hadj, hbond⟩ := ih t ht htn tclosed
    have hps := (Finset.mem_erase.mp hp).2
    have hqs := (Finset.mem_erase.mp hq).2
    by_cases hpmq : p < m ∧ m < q
    · have hpm := hpmq.1
      have hmq := hpmq.2
      have adjpm : ∀ r ∈ s, p < r → r < m → False := by
        intro r hr hpr hrm
        exact hadj r (Finset.mem_erase.mpr ⟨hrm.ne, hr⟩) hpr (hrm.trans hmq)
      have adjmq : ∀ r ∈ s, m < r → r < q → False := by
        intro r hr hmr hrq
        exact hadj r (Finset.mem_erase.mpr ⟨hmr.ne', hr⟩) (hpm.trans hmr) hrq
      let v := max (f p) (f q)
      let u := s.filter (fun r => r ≠ m ∧ v ≤ f r)
      have hu : u ⊂ s := Finset.filter_ssubset.mpr ⟨m, hm, by simp⟩
      have uclosed : IntervalImage f u := by
        intro a ha b hb k hak hkb
        obtain ⟨has, ham, hva⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbs, hbm, hvb⟩ := Finset.mem_filter.mp hb
        obtain ⟨r, hr, hfr⟩ := closed a has b hbs k hak hkb
        refine ⟨r, Finset.mem_filter.mpr ⟨hr, ?_, ?_⟩, hfr⟩
        · intro e
          subst r
          have := max_lt hbs hbm
          omega
        · omega
      have uconvex : ∀ a ∈ u, ∀ b ∈ u, ∀ r ∈ s, a < r → r < b → r ∈ u := by
        intro a ha b hb r hr har hrb
        obtain ⟨has, ham, hva⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbs, hbm, hvb⟩ := Finset.mem_filter.mp hb
        have hamax := max_lt has ham
        have hbmax := max_lt hbs hbm
        rcases hbond with hup | hdown
        · have vq : v = f q := by dsimp [v]; omega
          have right {z : Fin n} (hz : z ∈ s) (hzm : z ≠ m)
              (hvz : v ≤ f z) : m < z := by
            by_contra! hzmpos
            have hzt : z ∈ t := Finset.mem_erase.mpr ⟨hzm, hz⟩
            have hzp : z < p := by
              by_contra! hpz
              rcases hpz.eq_or_lt with e | hpz
              · subst z; rw [vq] at hvz; omega
              · exact hadj z hzt hpz (hzmpos.trans_lt hmq)
            have hzmax := max_lt hz hzm
            have hqz : f q < f z := lt_of_le_of_ne (by simpa [vq] using hvz)
              (fun e => (hzp.trans hpq).ne' (hinj e))
            exact (avoid z p m q hzp hpm hmq).2 (by omega) hqz hzmax
          have hma := right has ham hva
          refine Finset.mem_filter.mpr ⟨hr, (hma.trans har).ne', ?_⟩
          by_contra! hlow
          have hrp : f r < f p := by
            rw [vq] at hlow
            have hne : f r ≠ f p := fun e => (hpm.trans (hma.trans har)).ne (hinj e.symm)
            omega
          exact (avoid p m r b hpm (hma.trans har) hrb).1 hrp (by omega) hbmax
        · have vp : v = f p := by dsimp [v]; omega
          have left {z : Fin n} (hz : z ∈ s) (hzm : z ≠ m)
              (hvz : v ≤ f z) : z < m := by
            by_contra! hmz
            have hzt : z ∈ t := Finset.mem_erase.mpr ⟨hzm, hz⟩
            have hqz : q < z := by
              by_contra! hzq
              rcases hzq.lt_or_eq with hzq | e
              · exact hadj z hzt (hpm.trans_le hmz) hzq
              · subst z; rw [vp] at hvz; omega
            have hzmax := max_lt hz hzm
            have hpz : f p < f z := lt_of_le_of_ne (by simpa [vp] using hvz)
              (fun e => (hpq.trans hqz).ne (hinj e))
            exact (avoid p m q z hpm hmq hqz).1 (by omega) hpz hzmax
          have hbmpos := left hbs hbm hvb
          refine Finset.mem_filter.mpr ⟨hr, (hrb.trans hbmpos).ne, ?_⟩
          by_contra! hlow
          have hrq : f r < f q := by
            rw [vp] at hlow
            have hne : f r ≠ f q := fun e => (hrb.trans (hbmpos.trans hmq)).ne (hinj e)
            omega
          exact (avoid a r m q har (hrb.trans hbmpos) hmq).2 hrq (by omega) hamax
      have hvm : v < f m := max_lt_iff.mpr
        ⟨max_lt hps (Finset.mem_erase.mp hp).1, max_lt hqs (Finset.mem_erase.mp hq).1⟩
      by_cases hcon : v + 1 = f m
      · rcases hbond with hup | hdown
        · refine ⟨m, hm, q, hqs, hmq, adjmq, Or.inr ?_⟩
          dsimp [v] at hcon
          omega
        · refine ⟨p, hps, m, hm, hpm, adjpm, Or.inl ?_⟩
          dsimp [v] at hcon
          omega
      · obtain ⟨r, hr, hfr⟩ := closed q hqs m hm (v + 1) (by dsimp [v]; omega)
          (by omega)
        have hru : r ∈ u := Finset.mem_filter.mpr ⟨hr,
          (fun e => by subst r; omega), by omega⟩
        have hun : u.Nontrivial := by
          rcases hbond with hup | hdown
          · refine ⟨q, Finset.mem_filter.mpr ⟨hqs, (Finset.mem_erase.mp hq).1,
              by dsimp [v]; omega⟩, r, hru, ?_⟩
            intro e; subst r; dsimp [v] at hfr; omega
          · refine ⟨p, Finset.mem_filter.mpr ⟨hps, (Finset.mem_erase.mp hp).1,
              by dsimp [v]; omega⟩, r, hru, ?_⟩
            intro e; subst r; dsimp [v] at hfr; omega
        obtain ⟨a, ha, b, hb, hab, habadj, habbond⟩ := ih u hu hun uclosed
        exact ⟨a, (Finset.mem_filter.mp ha).1, b, (Finset.mem_filter.mp hb).1,
          hab, fun r hr har hrb => habadj r (uconvex a ha b hb r hr har hrb) har hrb,
          habbond⟩
    · refine ⟨p, hps, q, hqs, hpq, ?_, hbond⟩
      intro r hr hpr hrq
      by_cases e : r = m
      · subst r; exact hpmq ⟨hpr, hrq⟩
      · exact hadj r (Finset.mem_erase.mpr ⟨e, hr⟩) hpr hrq
  · have htne : t.Nonempty := hs.erase_nonempty
    obtain ⟨p, hp⟩ := htne
    have hps := (Finset.mem_erase.mp hp).2
    have hpm := (Finset.mem_erase.mp hp).1
    have only : ∀ r ∈ s, r = p ∨ r = m := by
      intro r hr
      by_cases hrm : r = m
      · exact Or.inr hrm
      · exact Or.inl (by
          by_contra hrp
          exact htn ⟨r, Finset.mem_erase.mpr ⟨hrm, hr⟩, p, hp, hrp⟩)
    have hfpm := max_lt hps hpm
    have hstep : f p + 1 = f m := by
      by_contra h
      obtain ⟨r, hr, hfr⟩ := closed p hps m hm (f p + 1) (by omega) (by omega)
      rcases only r hr with e | e <;> subst r <;> omega
    rcases lt_or_gt_of_ne hpm with hpos | hpos
    · exact ⟨p, hps, m, hm, hpos,
        fun r hr hpr hrm => by rcases only r hr with e | e <;> subst r <;> omega,
        Or.inl hstep⟩
    · exact ⟨m, hm, p, hps, hpos,
        fun r hr hmr hrp => by rcases only r hr with e | e <;> subst r <;> omega,
        Or.inr hstep⟩

/-- **No king permutation of length at least $2$ is separable.** For every $n \ge 2$, every
permutation $\sigma$ of $\{0, 1, \dots, n - 1\}$ in which adjacent entries never differ by exactly
$1$, that is, $|\sigma(i + 1) - \sigma(i)| \ne 1$ whenever $i + 1 < n$, contains the classical
pattern $2413$ or the classical pattern $3142$. Since the separable permutations are those
avoiding both $2413$ and $3142$, no such permutation is separable.

Source: Dan Li and Sergey Kitaev, *King Permutations and Partially Ordered Patterns*,
INTEGERS 26 (2026), Article A59, Theorem 2 (`integers-2026-A59-thm-2`). -/
public theorem king_permutation_not_separable (n : ℕ) (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n))
    (hking : ∀ i j : Fin n, (j : ℕ) = i + 1 →
      (σ i : ℕ) + 1 ≠ σ j ∧ (σ j : ℕ) + 1 ≠ σ i) :
    HasPattern σ ![1, 3, 0, 2] ∨ HasPattern σ ![2, 0, 3, 1]
    := by
  by_contra h
  have avoid : AvoidFour (fun i => (σ i : ℕ)) := by
    intro a b c d hab hbc hcd
    constructor
    · intro hca had hdb
      dsimp only at hca had hdb
      apply h
      left
      rw [hasPattern_iff_exists_orderEmbedding]
      refine ⟨OrderEmbedding.ofStrictMono ![a, b, c, d] ?_, ?_⟩
      · apply Fin.strictMono_iff_lt_succ.mpr
        intro i
        fin_cases i <;> simpa
      · intro i j
        change σ (![a, b, c, d] i) < σ (![a, b, c, d] j) ↔
          (![1, 3, 0, 2] : Fin 4 → Fin 4) i < (![1, 3, 0, 2] : Fin 4 → Fin 4) j
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Fin.lt_def] <;> omega
    · intro hbd hda hac
      dsimp only at hbd hda hac
      apply h
      right
      rw [hasPattern_iff_exists_orderEmbedding]
      refine ⟨OrderEmbedding.ofStrictMono ![a, b, c, d] ?_, ?_⟩
      · apply Fin.strictMono_iff_lt_succ.mpr
        intro i
        fin_cases i <;> simpa
      · intro i j
        change σ (![a, b, c, d] i) < σ (![a, b, c, d] j) ↔
          (![2, 0, 3, 1] : Fin 4 → Fin 4) i < (![2, 0, 3, 1] : Fin 4 → Fin 4) j
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Fin.lt_def] <;> omega
  have hs : (Finset.univ : Finset (Fin n)).Nontrivial := by
    refine ⟨⟨0, by omega⟩, Finset.mem_univ _, ⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
    simp
  have closed : IntervalImage (fun i => (σ i : ℕ)) Finset.univ := by
    intro a ha b hb k hak hkb
    obtain ⟨r, hr⟩ := σ.surjective ⟨k, lt_of_le_of_lt hkb (σ b).isLt⟩
    exact ⟨r, Finset.mem_univ _, congrArg Fin.val hr⟩
  obtain ⟨i, _, j, _, hij, hadj, hbond⟩ := adjacent_bond (fun i => (σ i : ℕ))
    (fun a b e => σ.injective (Fin.ext e)) avoid Finset.univ hs closed
  have hstep : (j : ℕ) = i + 1 := by
    by_contra hstep
    let k : Fin n := ⟨(i : ℕ) + 1, by omega⟩
    exact hadj k (Finset.mem_univ _) (Nat.lt_succ_self _) (by
      change (i : ℕ) + 1 < (j : ℕ)
      omega)
  exact hbond.elim (hking i j hstep).1 (hking i j hstep).2

end

end MetaMathlibExt
