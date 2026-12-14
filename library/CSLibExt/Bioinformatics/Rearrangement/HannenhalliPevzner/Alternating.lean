/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Orbits
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Alternating cycles of two matchings

Two perfect matchings `G` (gray) and `B` (black) of `0..N-1` form alternating cycles. Their orbits
under `σ = G ∘ B` come in pairs: each alternating cycle gives two orbits, and a point is never in
the same orbit as its black partner (`not_reach_B`). Replacing the two black edges `{u, B u}` and
`{v, B v}` by `{u, B v}` and `{B u, v}` (that is, composing `σ` with the transpositions `(u v)` and
`(B u B v)`) changes the number of orbits by two, zero or minus two according to whether `u` and `v`
are in one orbit, `u` and `B v` are, or neither (`nc_two_swp_*`). This is the standard fact that a
reversal splits, keeps or merges alternating cycles.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

open Function (forwardOrbit)

/-- `M` is a perfect matching of `0..N-1`: a fixed-point-free involution. -/
structure Matching (N : ℕ) (M : ℕ → ℕ) : Prop where
  /-- The partner of a point below `N` is below `N`. -/
  lt : ∀ x, x < N → M x < N
  /-- The partner of the partner is the point. -/
  inv : ∀ x, x < N → M (M x) = x
  /-- No point is its own partner. -/
  ne : ∀ x, x < N → M x ≠ x

variable {N : ℕ} {G B : ℕ → ℕ}

theorem Matching.permOn (hG : Matching N G) (hB : Matching N B) :
    PermOn N (G ∘ B) := by
  refine ⟨fun x hx => hG.lt _ (hB.lt _ hx), fun x y hx hy e => ?_⟩
  have e : G (B x) = G (B y) := e
  have e1 : B x = B y := by
    have := congrArg G e
    simpa [hG.inv _ (hB.lt _ hx), hG.inv _ (hB.lt _ hy)] using this
  have := congrArg B e1
  simpa [hB.inv _ hx, hB.inv _ hy] using this

theorem sigma_B_sigma (hG : Matching N G) (hB : Matching N B) {z : ℕ} (hz : z < N) :
    (G ∘ B) (B ((G ∘ B) z)) = B z := by
  have h1 : G (B z) < N := hG.lt _ (hB.lt _ hz)
  simp only [Function.comp_apply, hB.inv _ h1, hG.inv _ (hB.lt _ hz)]

theorem iter_B_iter (hG : Matching N G) (hB : Matching N B) (i : ℕ) {z : ℕ} (hz : z < N) :
    (G ∘ B)^[i] (B ((G ∘ B)^[i] z)) = B z := by
  have hp := hG.permOn hB
  induction i generalizing z with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
    rw [sigma_B_sigma hG hB (hp.iter_lt i hz)]
    exact ih hz

/-- **A point is never in the same orbit as its black partner.** -/
theorem not_reach_B (hG : Matching N G) (hB : Matching N B) {x : ℕ} (hx : x < N) :
    B x ∉ forwardOrbit (G ∘ B) x := by
  have hp := hG.permOn hB
  intro hr
  obtain ⟨k, hk⟩ := Function.mem_forwardOrbit.mp hr
  obtain ⟨i, hi⟩ : ∃ i, k = 2 * i ∨ k = 2 * i + 1 := ⟨k / 2, by omega⟩
  rcases hi with rfl | rfl
  · -- k = 2 i
    set y := (G ∘ B)^[i] x with hy
    have hyN : y < N := hp.iter_lt i hx
    have h1 : (G ∘ B)^[i] (B y) = B x := iter_B_iter hG hB i hx
    have h2 : (G ∘ B)^[i] y = B x := by
      rw [hy, ← Function.iterate_add_apply, ← hk]
      congr 1
      omega
    have := hp.iter_inj i (hB.lt _ hyN) hyN (h1.trans h2.symm)
    exact hB.ne _ hyN this
  · -- k = 2 i + 1
    set y := (G ∘ B)^[i] x with hy
    have hyN : y < N := hp.iter_lt i hx
    have h1 : (G ∘ B)^[i] (B y) = B x := iter_B_iter hG hB i hx
    have h2 : (G ∘ B)^[i] ((G ∘ B) y) = B x := by
      rw [hy, ← Function.iterate_succ_apply, ← Function.iterate_add_apply, ← hk]
      congr 1
      omega
    have := hp.iter_inj i (hp.lt _ hyN) (hB.lt _ hyN) (h2.trans h1.symm)
    have h3 : G (B y) = B y := this
    exact hG.ne _ (hB.lt _ hyN) h3

/-- The black partners of two points of one orbit are in one orbit. -/
theorem reach_B (hG : Matching N G) (hB : Matching N B) {x y : ℕ} (hx : x < N)
    (h : y ∈ forwardOrbit (G ∘ B) x) : B x ∈ forwardOrbit (G ∘ B) (B y) := by
  obtain ⟨k, rfl⟩ := Function.mem_forwardOrbit.mp h
  exact ⟨k, iter_B_iter hG hB k hx⟩

theorem Matching.inj (hB : Matching N B) {x y : ℕ} (hx : x < N) (hy : y < N) (e : B x = B y) :
    x = y := by
  have := congrArg B e
  rwa [hB.inv _ hx, hB.inv _ hy] at this

theorem iter_swp_of_not_hit_reach {σ : ℕ → ℕ} {u v x y : ℕ} (hx : ¬ Hit σ u v x) :
    y ∈ forwardOrbit (swp σ u v) x ↔ y ∈ forwardOrbit σ x := by
  simp only [Function.mem_forwardOrbit, iter_swp_of_not_hit hx]

theorem not_hit_of_not_reach {σ : ℕ → ℕ} {u v x : ℕ} (h1 : u ∉ forwardOrbit σ x)
    (h2 : v ∉ forwardOrbit σ x) : ¬ Hit σ u v x := by
  rintro ⟨k, hk | hk⟩
  · exact h1 ⟨k, hk⟩
  · exact h2 ⟨k, hk⟩

theorem reach_swp_of_reach {σ : ℕ → ℕ} {u v x : ℕ}
    (hx : u ∈ forwardOrbit σ x ∨ v ∈ forwardOrbit σ x) :
    u ∈ forwardOrbit (swp σ u v) x ∨ v ∈ forwardOrbit (swp σ u v) x := by
  have : Hit σ u v x := by
    rcases hx with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k, Or.inl hk⟩
    · exact ⟨k, Or.inr hk⟩
  obtain ⟨k, hk | hk⟩ := hit_swp_of_hit this
  · exact Or.inl ⟨k, hk⟩
  · exact Or.inr ⟨k, hk⟩

section TwoSwaps

variable (hG : Matching N G) (hB : Matching N B) {u v : ℕ} (hu : u < N) (hv : v < N)
  (huv : u ≠ v)
include hG hB hu hv huv

/-- **A reversal that splits a cycle.** If `u` and `v` are in one orbit, composing with the
transpositions `(u v)` and `(B u B v)` splits two orbits: the number of orbits grows by two. -/
theorem nc_two_swp_of_reach (hr : v ∈ forwardOrbit (G ∘ B) u) :
    nc (swp (swp (G ∘ B) u v) (B u) (B v)) N = nc (G ∘ B) N + 2 := by
  have hp := hG.permOn hB
  have hBu := hB.lt _ hu
  have hBv := hB.lt _ hv
  have e1 := nc_swp_of_reach hp hu hv huv hr
  have hp1 := hp.swp hu hv
  have hn1 : u ∉ forwardOrbit (G ∘ B) (B u) := fun h =>
    not_reach_B hG hB hu (hp.reach_symm hBu h)
  have hn2 : v ∉ forwardOrbit (G ∘ B) (B u) := fun h =>
    hn1 (reach_trans h (hp.reach_symm hu hr))
  have hhit : ¬ Hit (G ∘ B) u v (B u) := not_hit_of_not_reach hn1 hn2
  have hrB : B v ∈ forwardOrbit (G ∘ B) (B u) := hp.reach_symm hBv (reach_B hG hB hu hr)
  have hr1 : B v ∈ forwardOrbit (swp (G ∘ B) u v) (B u) :=
    (iter_swp_of_not_hit_reach hhit).mpr hrB
  have hne : B u ≠ B v := fun e => huv (hB.inj hu hv e)
  have e2 := nc_swp_of_reach hp1 hBu hBv hne hr1
  omega

/-- **A reversal that keeps the number of cycles.** If `u` and `B v` are in one orbit, composing
with the transpositions `(u v)` and `(B u B v)` merges two orbits and splits the result: the number
of orbits is unchanged. -/
theorem nc_two_swp_of_reach_B (hvu : B v ∈ forwardOrbit (G ∘ B) u) :
    nc (swp (swp (G ∘ B) u v) (B u) (B v)) N = nc (G ∘ B) N := by
  have hp := hG.permOn hB
  have hBu := hB.lt _ hu
  have hBv := hB.lt _ hv
  have hn : v ∉ forwardOrbit (G ∘ B) u := fun h =>
    not_reach_B hG hB hv (reach_trans (hp.reach_symm hu h) hvu)
  have e1 := nc_swp_of_not_reach hp hu hv hn
  have hp1 := hp.swp hu hv
  have hr1 : v ∈ forwardOrbit (swp (G ∘ B) u v) u := reach_swp_of_not_reach hp hv hn
  -- `B u` and `B v` are both in the merged orbit
  have hBv_u : u ∈ forwardOrbit (G ∘ B) (B v) := hp.reach_symm hu hvu
  have hBu_v : v ∈ forwardOrbit (G ∘ B) (B u) := by
    have := reach_B hG hB hu hvu
    rw [hB.inv _ hv] at this
    exact hp.reach_symm hv this
  have h1 : u ∈ forwardOrbit (swp (G ∘ B) u v) (B v) := by
    rcases reach_swp_of_reach (u := u) (v := v) (Or.inl hBv_u) with h | h
    · exact h
    · exact reach_trans h (hp1.reach_symm hu hr1)
  have h2 : u ∈ forwardOrbit (swp (G ∘ B) u v) (B u) := by
    rcases reach_swp_of_reach (u := u) (v := v) (Or.inr hBu_v) with h | h
    · exact h
    · exact reach_trans h (hp1.reach_symm hu hr1)
  have hr2 : B v ∈ forwardOrbit (swp (G ∘ B) u v) (B u) :=
    reach_trans h2 (hp1.reach_symm hBv h1)
  have hne : B u ≠ B v := fun e => huv (hB.inj hu hv e)
  have e2 := nc_swp_of_reach hp1 hBu hBv hne hr2
  omega

/-- **A reversal that merges two cycles.** If neither `v` nor `B v` is in the orbit of `u`,
composing with the transpositions `(u v)` and `(B u B v)` merges orbits twice: the number of orbits
drops by two. -/
theorem nc_two_swp_of_not_reach (hn : v ∉ forwardOrbit (G ∘ B) u)
    (hnB : B v ∉ forwardOrbit (G ∘ B) u) :
    nc (G ∘ B) N = nc (swp (swp (G ∘ B) u v) (B u) (B v)) N + 2 := by
  have hp := hG.permOn hB
  have hBu := hB.lt _ hu
  have hBv := hB.lt _ hv
  have e1 := nc_swp_of_not_reach hp hu hv hn
  have hp1 := hp.swp hu hv
  have hn1 : u ∉ forwardOrbit (G ∘ B) (B u) := fun h =>
    not_reach_B hG hB hu (hp.reach_symm hBu h)
  have hn2 : v ∉ forwardOrbit (G ∘ B) (B u) := by
    intro h
    have := reach_B hG hB hBu h
    rw [hB.inv _ hu] at this
    exact hnB (hp.reach_symm hBv this)
  have hn3 : u ∉ forwardOrbit (G ∘ B) (B v) := fun h => hnB (hp.reach_symm hBv h)
  have hn4 : v ∉ forwardOrbit (G ∘ B) (B v) := fun h =>
    not_reach_B hG hB hv (hp.reach_symm hBv h)
  have hhitu : ¬ Hit (G ∘ B) u v (B u) := not_hit_of_not_reach hn1 hn2
  have hhitv : ¬ Hit (G ∘ B) u v (B v) := not_hit_of_not_reach hn3 hn4
  have hnr : B v ∉ forwardOrbit (swp (G ∘ B) u v) (B u) := by
    rw [iter_swp_of_not_hit_reach hhitu]
    intro h
    have := reach_B hG hB hBu h
    rw [hB.inv _ hu, hB.inv _ hv] at this
    exact hn (hp.reach_symm hv this |> fun h' => h')
  have hne : B u ≠ B v := fun e => huv (hB.inj hu hv e)
  have e2 := nc_swp_of_not_reach hp1 hBu hBv hnr
  omega

end TwoSwaps

/-- A finite set with a fixed-point-free involution has an even number of elements. -/
theorem even_card_of_involution {α : Type*} (s : Finset α) (g : α → α)
    (hmem : ∀ a ∈ s, g a ∈ s) (hinv : ∀ a ∈ s, g (g a) = a) (hne : ∀ a ∈ s, g a ≠ a) :
    Even s.card := by
  classical
  rw [← ZMod.natCast_eq_zero_iff_even]
  have h1 : ((s.card : ℕ) : ZMod 2) = ∑ _a ∈ s, (1 : ZMod 2) := by simp
  rw [h1]
  refine Finset.sum_involution (fun a _ => g a) (fun a _ => ?_) (fun a ha _ => hne a ha)
    hmem (fun a ha => hinv a ha)
  decide

theorem mem_fixPts_comp {x : ℕ} : x ∈ fixPts (G ∘ B) N ↔ x < N ∧ G (B x) = x :=
  mem_fixPts

section Parity

variable (hG : Matching N G) (hB : Matching N B)
include hG hB

/-- The black partners of the points of an orbit are the points of an orbit. -/
theorem image_B_orb {x : ℕ} (hx : x < N) :
    (orb (G ∘ B) N x).image B = orb (G ∘ B) N (B x) := by
  classical
  have hp := hG.permOn hB
  ext y
  simp only [Finset.mem_image, mem_orb]
  constructor
  · rintro ⟨z, ⟨hz, hxz⟩, rfl⟩
    exact ⟨hB.lt _ hz, hp.reach_symm (hB.lt _ hz) (reach_B hG hB hx hxz)⟩
  · rintro ⟨hy, hr⟩
    refine ⟨B y, ⟨hB.lt _ hy, ?_⟩, hB.inv _ hy⟩
    have := reach_B hG hB (hB.lt _ hx) hr
    rw [hB.inv _ hx] at this
    exact hp.reach_symm (hB.lt _ hy) this

/-- **The number of orbits is even**: the black partner map pairs the orbits. -/
theorem even_nc : Even (nc (G ∘ B) N) := by
  classical
  have hp := hG.permOn hB
  unfold nc cls
  have hcls : ∀ O ∈ (Finset.range N).image (orb (G ∘ B) N), ∃ x < N, O = orb (G ∘ B) N x := by
    intro O hO
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO
    exact ⟨x, Finset.mem_range.mp hx, rfl⟩
  refine even_card_of_involution _ (fun O => O.image B) ?_ ?_ ?_
  · intro O hO
    obtain ⟨x, hx, rfl⟩ := hcls O hO
    rw [image_B_orb hG hB hx]
    exact Finset.mem_image.mpr ⟨B x, Finset.mem_range.mpr (hB.lt _ hx), rfl⟩
  · intro O hO
    obtain ⟨x, hx, rfl⟩ := hcls O hO
    rw [image_B_orb hG hB hx, image_B_orb hG hB (hB.lt _ hx), hB.inv _ hx]
  · intro O hO e
    obtain ⟨x, hx, rfl⟩ := hcls O hO
    rw [image_B_orb hG hB hx] at e
    have hmem : B x ∈ orb (G ∘ B) N (B x) := hp.mem_orb_self (hB.lt _ hx)
    rw [e] at hmem
    exact not_reach_B hG hB hx (mem_orb.mp hmem).2

/-- The number of fixed points is even: the black partner of a fixed point is one. -/
theorem even_fix : Even (fixPts (G ∘ B) N).card := by
  classical
  refine even_card_of_involution _ B ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxN, hfx⟩ := mem_fixPts_comp.mp hx
    refine mem_fixPts_comp.mpr ⟨hB.lt _ hxN, ?_⟩
    have h1 : G x = B x := by
      have := congrArg G hfx
      rw [hG.inv _ (hB.lt _ hxN)] at this
      exact this.symm
    rw [hB.inv _ hxN, h1]
  · intro x hx
    exact hB.inv _ (mem_fixPts_comp.mp hx).1
  · intro x hx
    exact hB.ne _ (mem_fixPts_comp.mp hx).1

end Parity

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner
