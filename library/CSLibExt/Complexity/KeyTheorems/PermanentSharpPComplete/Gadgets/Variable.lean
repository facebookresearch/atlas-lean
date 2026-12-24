/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.Toolkit

/-!
# The variable gadget

A hub (`none`, no self-loop) with a true path `some (true, 0), …, some (true, m - 1)` and a false
path `some (false, 0), …, some (false, m - 1)`, each path vertex with a self-loop; the edges are
hub → first vertex of each path, each path vertex → the next one, last vertex → hub. Position
`r` of the column carries `occ r : Option (Bool × Bool)`: `none` (no occurrence) or
`some (b, u)`, an occurrence on path `b` whose coupled edge, the edge into `some (b, r)`, is used
(`u = true`: its tail's row is the unit row at `some (b, r)`) or unused (`u = false`: the edge is
absent).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets

variable {R : Type*} [CommRing R]

-- The predecessor on path $b$ of a position $r$ of `Fin m`: `none` (the hub) if $r = 0$, and
-- `some (b, r - 1)` otherwise.
def varPrev {m : ℕ} (b : Bool) (r : Fin m) : Option (Bool × Fin m) :=
  if h : (r : ℕ) = 0 then none else some (b, ⟨r - 1, by omega⟩)

/-- **The variable gadget.** Let $m$ be a length and $\omega$ a map assigning to each position
$r < m$ either no occurrence or an occurrence $\omega(r) = (b, u)$ with
$b, u \in \{\mathrm{false}, \mathrm{true}\}$. The variable gadget is the square matrix indexed by
a hub $h$ and the path vertices $(b, r)$, $b \in \{\mathrm{false}, \mathrm{true}\}$, $r < m$,
whose entry $(x, y)$ is read as the weight of the edge $x \to y$. Write $\pi(b, r)$ for $h$ if
$r = 0$ and for $(b, r - 1)$ otherwise, and $[P]$ for $1$ if $P$ holds and $0$ otherwise. If
$x = \pi(b, r)$ for some $b, r$ with $\omega(r) = (b, \mathrm{true})$, the entry is $1$ if
$y = (b, r)$ for some such $b, r$ and $0$ otherwise. Otherwise it is
$[x = y \ne h] + [\exists b, r,\ x = \pi(b, r) \wedge y = (b, r) \wedge
\omega(r) \ne (b, \mathrm{false})] + [\exists b, r,\ x = (b, r) \wedge r + 1 = m \wedge y = h]$.
-/
def varMat (m : ℕ) (occ : Fin m → Option (Bool × Bool)) :
    Matrix (Option (Bool × Fin m)) (Option (Bool × Fin m)) R :=
  Matrix.of fun x y =>
    -- the row of `x` is forced when `x` is the tail of a used coupled edge into some `some (b, r)`
    if ∃ b r, varPrev b r = x ∧ occ r = some (b, true) then
      (if ∃ b r, varPrev b r = x ∧ occ r = some (b, true) ∧ y = some (b, r) then 1 else 0)
    else
      (if x = y ∧ x.isSome then 1 else 0) +
      (if ∃ b r, varPrev b r = x ∧ y = some (b, r) ∧ occ r ≠ some (b, false) then 1 else 0) +
      (if ∃ b r, x = some (b, r) ∧ (r : ℕ) + 1 = m ∧ y = none then 1 else 0)

section Cover

variable {m : ℕ}

theorem varPrev_eq_none {b : Bool} {r : Fin m} : varPrev b r = none ↔ (r : ℕ) = 0 := by
  unfold varPrev
  split_ifs with h <;> simp [h]

theorem varPrev_eq_some {b c : Bool} {r s : Fin m} :
    varPrev b r = some (c, s) ↔ c = b ∧ (s : ℕ) + 1 = r := by
  unfold varPrev
  split_ifs with h
  · simp only [false_iff, not_and]
    intro _; omega
  · simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨rfl, h'⟩; exact ⟨rfl, by omega⟩
    · rintro ⟨rfl, h'⟩; exact ⟨rfl, by omega⟩

theorem varPrev_ne_some_self (b c : Bool) (r : Fin m) : varPrev b r ≠ some (c, r) := by
  rw [Ne, varPrev_eq_some]; omega

theorem val_eq_of_varPrev_eq {b c : Bool} {r s : Fin m} (h : varPrev b r = varPrev c s) :
    r = s := by
  rcases hr : varPrev b r with _ | ⟨d, t⟩
  · rw [hr, eq_comm, varPrev_eq_none] at h
    rw [varPrev_eq_none] at hr
    exact Fin.ext (by omega)
  · rw [hr, eq_comm, varPrev_eq_some] at h
    rw [varPrev_eq_some] at hr
    exact Fin.ext (by omega)

-- For $0 < m$ and a path $b$, the successor map of the cover of the variable gadget through
-- path $b$: the hub `none` goes to `some (b, 0)`; `some (b, r)` goes to `some (b, r + 1)` if
-- $r + 1 < m$ and to `none` otherwise; and `some (c, r)` with $c \ne b$ is fixed.
def varCyc (hm : 0 < m) (b : Bool) : Option (Bool × Fin m) → Option (Bool × Fin m)
  | none => some (b, ⟨0, hm⟩)
  | some (c, r) =>
    if c = b then (if h : (r : ℕ) + 1 < m then some (b, ⟨r + 1, h⟩) else none) else some (c, r)

theorem varCyc_succ (hm : 0 < m) (b : Bool) (r : Fin m) (h : (r : ℕ) + 1 < m) :
    varCyc hm b (some (b, r)) = some (b, ⟨r + 1, h⟩) := by
  simp [varCyc, h]

theorem varCyc_last (hm : 0 < m) (b : Bool) (r : Fin m) (h : (r : ℕ) + 1 = m) :
    varCyc hm b (some (b, r)) = none := by
  simp [varCyc, show ¬ ((r : ℕ) + 1 < m) by omega]

theorem varCyc_other (hm : 0 < m) {b c : Bool} (hc : c ≠ b) (r : Fin m) :
    varCyc hm b (some (c, r)) = some (c, r) := by
  simp [varCyc, hc]

theorem varCyc_varPrev (hm : 0 < m) (b : Bool) (r : Fin m) :
    varCyc hm b (varPrev b r) = some (b, r) := by
  unfold varPrev
  split_ifs with h
  · simp only [varCyc, Option.some.injEq, Prod.mk.injEq, true_and]
    exact Fin.ext h.symm
  · rw [varCyc_succ hm b _ (by simp; omega)]
    simp only [Option.some.injEq, Prod.mk.injEq, true_and]
    exact Fin.ext (by simp; omega)

theorem varCyc_varPrev_not (hm : 0 < m) (b : Bool) (r : Fin m) :
    varCyc hm b (varPrev (!b) r) ≠ some (!b, r) := by
  unfold varPrev
  split_ifs with h
  · cases b <;> simp [varCyc]
  · rw [varCyc_other hm (by cases b <;> simp)]
    simp only [ne_eq, Option.some.injEq, Prod.mk.injEq, true_and, Fin.ext_iff]
    omega

theorem varCyc_injective (hm : 0 < m) (b : Bool) : Function.Injective (varCyc hm b) := by
  rintro (_ | ⟨c, r⟩) (_ | ⟨d, s⟩) h
  · rfl
  · simp only [varCyc] at h
    split_ifs at h <;> simp_all [Fin.ext_iff]
  · simp only [varCyc] at h
    split_ifs at h <;> simp_all [Fin.ext_iff]
  · simp only [varCyc] at h
    split_ifs at h <;> simp_all [Fin.ext_iff]
    omega

-- For $0 < m$ and a path $b$, the map `varCyc` of the cover through path $b$, as a permutation
-- of `Option (Bool × Fin m)`.
noncomputable def varCycPerm (hm : 0 < m) (b : Bool) : Equiv.Perm (Option (Bool × Fin m)) :=
  Equiv.ofBijective (varCyc hm b) (varCyc_injective hm b).bijective_of_finite

theorem varCycPerm_apply (hm : 0 < m) (b : Bool) (x : Option (Bool × Fin m)) :
    varCycPerm hm b x = varCyc hm b x := rfl

/- The edges of the variable gadget: a nonzero entry is a self-loop at a path vertex, an edge
into a path vertex from its predecessor, or an edge from the last vertex of a path to the hub. -/
theorem varMat_ne_zero {occ : Fin m → Option (Bool × Bool)} {x y : Option (Bool × Fin m)}
    (h : (varMat m occ : Matrix _ _ R) x y ≠ 0) :
    (x = y ∧ x.isSome) ∨ (∃ b r, varPrev b r = x ∧ y = some (b, r)) ∨
      (∃ b r, x = some (b, r) ∧ (r : ℕ) + 1 = m ∧ y = none) := by
  simp only [varMat, Matrix.of_apply] at h
  by_cases hA : ∃ b r, varPrev b r = x ∧ occ r = some (b, true)
  · rw [ite_eq_left hA] at h
    by_cases hB : ∃ b r, varPrev b r = x ∧ occ r = some (b, true) ∧ y = some (b, r)
    · obtain ⟨b, r, h1, -, h3⟩ := hB
      exact Or.inr (Or.inl ⟨b, r, h1, h3⟩)
    · rw [ite_eq_right hB] at h
      exact absurd rfl h
  · rw [ite_eq_right hA] at h
    by_cases hC : x = y ∧ x.isSome
    · exact Or.inl hC
    by_cases hD : ∃ b r, varPrev b r = x ∧ y = some (b, r) ∧ occ r ≠ some (b, false)
    · obtain ⟨b, r, h1, h2, -⟩ := hD
      exact Or.inr (Or.inl ⟨b, r, h1, h2⟩)
    by_cases hE : ∃ b r, x = some (b, r) ∧ (r : ℕ) + 1 = m ∧ y = none
    · exact Or.inr (Or.inr hE)
    rw [ite_eq_right hC, ite_eq_right hD, ite_eq_right hE] at h
    simp at h

/- A permutation using only edges of the variable gadget is one of the two covers. -/
theorem eq_varCyc_of_adj (hm : 0 < m) (σ : Equiv.Perm (Option (Bool × Fin m)))
    (H : ∀ x, (x = σ x ∧ x.isSome) ∨ (∃ b r, varPrev b r = x ∧ σ x = some (b, r)) ∨
      (∃ b r, x = some (b, r) ∧ (r : ℕ) + 1 = m ∧ σ x = none)) :
    ∃ b, ∀ x, σ x = varCyc hm b x := by
  obtain ⟨b, hb⟩ : ∃ b, σ none = some (b, ⟨0, hm⟩) := by
    rcases H none with ⟨-, h⟩ | ⟨b, r, h1, h2⟩ | ⟨b, r, h1, -⟩
    · simp at h
    · refine ⟨b, ?_⟩
      rw [h2]
      congr
      exact Fin.ext (varPrev_eq_none.1 h1)
    · simp at h1
  refine ⟨b, ?_⟩
  -- the path `b` is traversed
  have hpath : ∀ k (hk : k < m), σ (varPrev b ⟨k, hk⟩) = some (b, ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero => intro hk; rw [show varPrev b (⟨0, hk⟩ : Fin m) = none by simp [varPrev]]; exact hb
    | succ k ih =>
      intro hk
      have hp : varPrev b (⟨k + 1, hk⟩ : Fin m) = some (b, ⟨k, by omega⟩) := by
        rw [varPrev_eq_some]; exact ⟨rfl, rfl⟩
      rw [hp]
      have ih' := ih (by omega)
      rcases H (some (b, ⟨k, by omega⟩)) with ⟨h, -⟩ | ⟨c, s, h1, h2⟩ | ⟨c, s, h1, h2, -⟩
      · exact absurd (σ.injective (h.symm.trans ih'.symm))
          (Ne.symm (varPrev_ne_some_self _ _ _))
      · rw [varPrev_eq_some] at h1
        obtain ⟨rfl, h1⟩ := h1
        rw [h2]
        congr
        exact Fin.ext (by simp only at h1 ⊢; omega)
      · simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at h1
        obtain ⟨-, h1⟩ := h1
        omega
  have hb' : ∀ r : Fin m, σ (some (b, r)) = varCyc hm b (some (b, r)) := by
    intro r
    by_cases hr : (r : ℕ) + 1 < m
    · rw [varCyc_succ hm b r hr, ← hpath _ hr,
        show varPrev b (⟨r + 1, hr⟩ : Fin m) = some (b, r) from varPrev_eq_some.2 ⟨rfl, rfl⟩]
    · rw [varCyc_last hm b r (by omega)]
      have hr' := hpath r r.2
      rcases H (some (b, r)) with ⟨h, -⟩ | ⟨c, s, h1, -⟩ | ⟨c, s, -, -, h2⟩
      · exact absurd (σ.injective (h.symm.trans hr'.symm))
          (Ne.symm (varPrev_ne_some_self _ _ _))
      · rw [varPrev_eq_some] at h1
        omega
      · exact h2
  -- the other path is fixed
  have hlast : σ (some (b, ⟨m - 1, by omega⟩)) = none := by
    rw [hb', varCyc_last hm b _ (by simp; omega)]
  have hother : ∀ c, c ≠ b → ∀ k (r : Fin m), (r : ℕ) + 1 + k = m →
      σ (some (c, r)) = some (c, r) := by
    intro c hc k
    induction k with
    | zero =>
      intro r hr
      rcases H (some (c, r)) with ⟨h, -⟩ | ⟨d, s, h1, -⟩ | ⟨d, s, -, -, h2⟩
      · exact h.symm
      · rw [varPrev_eq_some] at h1
        omega
      · rw [← hlast] at h2
        have := σ.injective h2
        simp only [Option.some.injEq, Prod.mk.injEq] at this
        exact absurd this.1 hc
    | succ k ih =>
      intro r hr
      rcases H (some (c, r)) with ⟨h, -⟩ | ⟨d, s, h1, h2⟩ | ⟨d, s, h1, h2, -⟩
      · exact h.symm
      · rw [varPrev_eq_some] at h1
        obtain ⟨rfl, h1⟩ := h1
        have h3 := ih s (by omega)
        rw [← h3] at h2
        have := σ.injective h2
        simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at this
        omega
      · simp only [Option.some.injEq, Prod.mk.injEq] at h1
        omega
  rintro (_ | ⟨c, r⟩)
  · exact hb
  · by_cases hc : c = b
    · subst hc; exact hb' r
    · rw [varCyc_other hm hc, hother c hc (m - 1 - r) r (by omega)]

/- Every edge of the cover through path `b` has weight one when the occurrences are consistent
with `b`. -/
theorem varMat_varCyc_eq_one (hm : 0 < m) (occ : Fin m → Option (Bool × Bool)) (b : Bool)
    (hg : ∀ r, occ r ≠ some (b, false) ∧ occ r ≠ some (!b, true))
    (x : Option (Bool × Fin m)) : (varMat m occ : Matrix _ _ R) x (varCyc hm b x) = 1 := by
  simp only [varMat, Matrix.of_apply]
  by_cases hA : ∃ c s, varPrev c s = x ∧ occ s = some (c, true)
  · rw [ite_eq_left hA, ite_eq_left]
    obtain ⟨c, s, h1, h2⟩ := hA
    have hc : c = b := by
      have := (hg s).2
      cases b <;> cases c <;> simp_all
    subst hc
    exact ⟨c, s, h1, h2, by rw [← h1, varCyc_varPrev]⟩
  · rw [ite_eq_right hA]
    rcases x with _ | ⟨c, r⟩
    · rw [ite_eq_right (by simp), ite_eq_left ⟨b, ⟨0, hm⟩, by simp [varPrev], rfl, (hg _).1⟩,
        ite_eq_right (by simp)]
      simp
    · by_cases hc : c = b
      · subst hc
        by_cases hr : (r : ℕ) + 1 < m
        · rw [varCyc_succ hm c r hr, ite_eq_right (by simp [Fin.ext_iff]),
            ite_eq_left ⟨c, ⟨r + 1, hr⟩, by rw [varPrev_eq_some]; exact ⟨rfl, rfl⟩, rfl, (hg _).1⟩,
            ite_eq_right (by simp)]
          simp
        · rw [varCyc_last hm c r (by omega), ite_eq_right (by simp), ite_eq_right (by simp),
            ite_eq_left ⟨c, r, rfl, by omega, rfl⟩]
          simp
      · rw [varCyc_other hm hc, ite_eq_left ⟨rfl, rfl⟩, ite_eq_right, ite_eq_right (by simp)]
        · simp
        · rintro ⟨d, s, h1, h2, -⟩
          rw [h2] at h1
          exact varPrev_ne_some_self _ _ _ h1

/- The weight of the cover through path `b`. -/
theorem prod_varCyc (hm : 0 < m) (occ : Fin m → Option (Bool × Bool)) (b : Bool) :
    ∏ x, (varMat m occ : Matrix _ _ R) x (varCycPerm hm b x) =
      if ∀ r, occ r ≠ some (b, false) ∧ occ r ≠ some (!b, true) then 1 else 0 := by
  split_ifs with hg
  · exact Finset.prod_eq_one fun x _ => varMat_varCyc_eq_one hm occ b hg x
  · simp only [not_forall, not_and_or, not_not] at hg
    obtain ⟨r, hr | hr⟩ := hg
    · refine Finset.prod_eq_zero (Finset.mem_univ (varPrev b r)) ?_
      rw [varCycPerm_apply, varCyc_varPrev]
      simp only [varMat, Matrix.of_apply]
      rw [ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right (by simp)]
      · simp
      · rintro ⟨c, s, -, h2, h3⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        exact h3 hr
      · rintro ⟨h, -⟩
        exact varPrev_ne_some_self _ _ _ h
      · rintro ⟨c, s, h1, h2⟩
        rw [val_eq_of_varPrev_eq h1, hr] at h2
        simp at h2
    · refine Finset.prod_eq_zero (Finset.mem_univ (varPrev (!b) r)) ?_
      rw [varCycPerm_apply]
      simp only [varMat, Matrix.of_apply]
      rw [ite_eq_left ⟨!b, r, rfl, hr⟩, ite_eq_right]
      rintro ⟨c, s, h1, h2, h3⟩
      have hs := val_eq_of_varPrev_eq h1
      subst hs
      rw [hr] at h2
      simp only [Option.some.injEq, Prod.mk.injEq, and_true] at h2
      rw [← h2] at h3
      exact varCyc_varPrev_not hm b s h3

theorem varCyc_cond_iff (occ : Fin m → Option (Bool × Bool)) (b : Bool) :
    (∀ r, occ r ≠ some (b, false) ∧ occ r ≠ some (!b, true)) ↔
      (∀ r u, occ r = some (b, u) → u = true) ∧ (∀ r u, occ r = some (!b, u) → u = false) := by
  constructor
  · intro h
    refine ⟨fun r u hu => ?_, fun r u hu => ?_⟩ <;> cases u
    · exact absurd hu (h r).1
    · rfl
    · rfl
    · exact absurd hu (h r).2
  · rintro ⟨h1, h2⟩ r
    exact ⟨fun h => absurd (h1 r _ h) (by simp), fun h => absurd (h2 r _ h) (by simp)⟩

end Cover

/-- **The permanent of the variable gadget.** For $0 < m$ and occurrences $\omega$, the permanent of
the variable gadget of length $m$ with occurrences $\omega$ is $[A] + [B]$, where $A$ says that
every position $r$ with $\omega(r) = (\mathrm{true}, u)$ has $u = \mathrm{true}$ and every
position with $\omega(r) = (\mathrm{false}, u)$ has $u = \mathrm{false}$, $B$ says the same with
the two values of $u$ exchanged, and $[P]$ is $1$ if $P$ holds and $0$ otherwise. -/
theorem pm_varMat (m : ℕ) (hm : 0 < m) (occ : Fin m → Option (Bool × Bool)) :
    pm (varMat m occ : Matrix _ _ R) =
      (if (∀ r u, occ r = some (true, u) → u = true) ∧
          (∀ r u, occ r = some (false, u) → u = false) then 1 else 0) +
      (if (∀ r u, occ r = some (true, u) → u = false) ∧
          (∀ r u, occ r = some (false, u) → u = true) then 1 else 0) := by
  have hne : varCycPerm hm true ≠ varCycPerm hm false := by
    intro h
    have := congrArg (fun σ : Equiv.Perm _ => σ none) h
    simp [varCycPerm_apply, varCyc] at this
  unfold pm
  rw [Fintype.sum_eq_add (varCycPerm hm true) (varCycPerm hm false) hne, prod_varCyc,
    prod_varCyc]
  · refine congrArg₂ (· + ·) (if_congr ?_ rfl rfl) (if_congr ?_ rfl rfl)
    · exact varCyc_cond_iff occ true
    · exact (varCyc_cond_iff occ false).trans and_comm
  · rintro σ ⟨h1, h2⟩
    by_contra hσ
    have hx : ∀ x, (varMat m occ : Matrix _ _ R) x (σ x) ≠ 0 := fun x hx =>
      hσ (Finset.prod_eq_zero (Finset.mem_univ x) hx)
    obtain ⟨b, hb⟩ := eq_varCyc_of_adj hm σ fun x => varMat_ne_zero (hx x)
    have : σ = varCycPerm hm b := Equiv.ext fun x => hb x
    cases b
    · exact h2 this
    · exact h1 this

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets
