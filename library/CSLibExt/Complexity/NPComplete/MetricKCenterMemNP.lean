/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MetricKCenterDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# METRIC K-CENTER belongs to NP

Write `d(u, v)` for the entries of the distance matrix of an instance `(d, k, B)` with `N` rows.
A certificate is a list `F` of centers, a list `A` giving a center `A_c` to each vertex `c`, and
a table `T` of the sums `T_{v,u,w} = d(v, u) + d(v, w)` for all vertices `v`, `u` and `w`. The
check `check i C` asks that

* every row has exactly one zero entry;
* every row has `N` entries, and `d(u, w) = 0` implies `d(v, w) = d(u, v)` for all vertices `u`,
  `v` and `w`; with one zero per row, this says that the zero entries are the diagonal entries
  and that the matrix is symmetric;
* `T` is an `N × N × N` table with `T_{v,u,w} = d(v, u) + d(v, w)`, and `d(u, w) ≤ T_{v,u,w}`
  for all vertices `v`, `u` and `w`; with symmetry, this is the triangle inequality;
* `0 < k ≤ N` and `0 < B`;
* `F` has at most `k` entries, all below `N`, and `A` has `N` entries, each `A_c` an entry of `F`
  with `d(c, A_c) ≤ B`.

The tests compare rows, entries and sums position by position; only the distance from a vertex to
its center is read at an index, the center's. On the raw encodings each test is then a loop over
frames, a comparison of binary values (two of them, or the number of frames of a list and one),
or a test whether a payload is empty, all from `Cslib.Complexity.PolynomialEncoding.FrameLoop`. A
finite-state scan marks the zero entries of each row, and the SUBSET-SUM verifier
`Cslib.Complexity.Karp.SSVerify.ssCheck`, with the mask that selects both summands, checks the
sums.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed, feasible instance,
  and a well-formed instance passes the certificate built from a list of at most `k` centers
  below `N` and an assignment of each vertex to one of them within distance `B`.
* `length_certificate_le`: on an encoding `x` of a well-formed instance, that certificate has at
  most `12 (|x| + 1)⁴` bits whenever there are at most `k` centers, all below `N`, and each vertex
  is assigned one of them.
* `verify`, `polyVerify`, `checkRaw_eq`: the verifier asks that the instance and the certificate
  decode and that the check on their raw encodings passes; it takes polynomial time, and on
  decoded inputs the raw check is `check`.
* `metricKCenter_mem_NP`: METRIC K-CENTER belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MetricKCenter

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open KCenter (KCenterInstance KCenterFeasible)

/-! ### Lists read position by position -/

-- Membership proofs of other problems carry private glue of this kind (lists read position by
-- position, decoded binary payloads, lengths of encodings); it is kept private here too, so that
-- the maintainers can fold the copies into shared lemmas later.

-- `all` over a list, read position by position.
private theorem all_iff_getD {α : Type} {l : List α} (d : α) (f : α → Bool) :
    l.all f = true ↔ ∀ j < l.length, f (l.getD j d) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h j hj
    rw [List.getD_eq_getElem _ _ hj]
    exact h _ (List.getElem_mem hj)
  · intro h a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    have h' := h j hj
    rwa [List.getD_eq_getElem _ _ hj] at h'

-- A lockstep test over two lists, read position by position.
private theorem zip_all_iff {α β : Type} {l₁ : List α} {l₂ : List β} (d₁ : α) (d₂ : β)
    (f : α × β → Bool) :
    (decide (l₁.length = l₂.length) && (l₁.zip l₂).all f) = true ↔
      l₁.length = l₂.length ∧ ∀ j < l₁.length, f (l₁.getD j d₁, l₂.getD j d₂) = true := by
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun j hj => ?_⟩
    have hj' : j < l₂.length := hl ▸ hj
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj']
    apply h
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp [hj, hj'], by simp⟩
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun p hp => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    simp only [List.length_zip, lt_min_iff] at hj
    have h' := h j hj.1
    rw [List.getD_eq_getElem _ _ hj.1, List.getD_eq_getElem _ _ hj.2] at h'
    simpa [List.getElem_zip] using h'

-- A list of naturals has exactly one zero entry if and only if some position holds its only zero.
private theorem count_zero_eq_one_iff (r : List ℕ) :
    r.count 0 = 1 ↔ ∃ u < r.length, ∀ v < r.length, (r.getD v 0 = 0 ↔ v = u) := by
  induction r with
  | nil => simp
  | cons x r ih =>
    rw [List.count_cons]
    by_cases hx : x = 0
    · subst hx
      simp only [beq_self_eq_true, ↓reduceIte, Nat.add_eq_right, List.count_eq_zero]
      constructor
      · intro h
        refine ⟨0, by simp, fun v hv => ?_⟩
        cases v with
        | zero => simp
        | succ v =>
          have hv' : v < r.length := by simpa using hv
          simp only [List.getD_cons_succ, Nat.add_one_ne_zero, iff_false]
          rw [List.getD_eq_getElem _ _ hv']
          intro h0
          exact h (h0 ▸ List.getElem_mem hv')
      · rintro ⟨u, -, h⟩
        have hu0 : u = 0 := ((h 0 (by simp)).mp (by simp)).symm
        subst hu0
        intro hm
        obtain ⟨v, hv, hv0⟩ := List.mem_iff_getElem.mp hm
        have := (h (v + 1) (by simpa using hv)).mp (by
          rw [List.getD_cons_succ, List.getD_eq_getElem _ _ hv, hv0])
        omega
    · simp only [beq_iff_eq, hx, ↓reduceIte, Nat.add_zero]
      rw [ih]
      constructor
      · rintro ⟨u, hu, h⟩
        refine ⟨u + 1, by simpa using hu, fun v hv => ?_⟩
        cases v with
        | zero => simp [hx]
        | succ v => simpa using h v (by simpa using hv)
      · rintro ⟨u, hu, h⟩
        cases u with
        | zero => exact absurd ((h 0 (by simp)).mpr rfl) (by simpa using hx)
        | succ u =>
          refine ⟨u, by simpa using hu, fun v hv => ?_⟩
          simpa using h (v + 1) (by simpa using hv)

/-! ### The check on decoded instances -/

/-- The certificate: a list `F` of centers, a list `A` giving a center `A_c` to each vertex `c`,
and a table `T`, which the check compares with the sums `T_{v,u,w} = d(v, u) + d(v, w)`. -/
private abbrev Certificate := List ℕ × List ℕ × List (List (List ℕ))

/-- Whether a row has exactly one zero entry. -/
private def oneZero (r : List ℕ) : Bool := decide (r.count 0 = 1)

/-- For `e = d(u, v)`, `a = d(u, w)` and `b = d(v, w)`: `a = 0` implies `b = e`. -/
private def symCell (e a b : ℕ) : Bool := !decide (a = 0) || decide (b = e)

/-- The rows `ru` of `u` and `rv` of `v`, with `e = d(u, v)`, have the same length and pass
`symCell` at every column. -/
private def symPair (ru : List ℕ) (e : ℕ) (rv : List ℕ) : Bool :=
  decide (ru.length = rv.length) && (ru.zip rv).all fun p => symCell e p.1 p.2

/-- The row `ru` of `u` has one entry for each row of `D`, and passes `symPair` with the row `rv`
of each vertex `v`, with `e = d(u, v)`. -/
private def symRow (D : List (List ℕ)) (ru : List ℕ) : Bool :=
  decide (ru.length = D.length) && (ru.zip D).all fun p => symPair ru p.1 p.2

/-- With `rv` the row of `v` and `e = d(v, u)`: `Tvu` has one entry for each entry of `rv`, and
`T_{v,u,w} = e + d(v, w)` for every `w`. -/
private def sumPair (rv : List ℕ) (e : ℕ) (Tvu : List ℕ) : Bool :=
  decide (rv.length = Tvu.length) && (rv.zip Tvu).all fun p => decide (e + p.1 = p.2)

/-- With `rv` the row of `v`: `Tv` has one entry for each entry `e = d(v, u)` of `rv`, and that
entry `T_{v,u,·}` passes `sumPair` with `rv` and `e`. -/
private def sumRow (rv : List ℕ) (Tv : List (List ℕ)) : Bool :=
  decide (rv.length = Tv.length) && (rv.zip Tv).all fun p => sumPair rv p.1 p.2

/-- `T` has one entry `T_{v,·,·}` for each row `rv` of `D`, and each passes `sumRow` with `rv`. -/
private def sumsOk (D : List (List ℕ)) (T : List (List (List ℕ))) : Bool :=
  decide (D.length = T.length) && (D.zip T).all fun p => sumRow p.1 p.2

/-- With `ru` the row of `u`: `Tvu` has one entry for each entry of `ru`, and
`d(u, w) ≤ T_{v,u,w}` for every `w`. -/
private def lePair (ru Tvu : List ℕ) : Bool :=
  decide (ru.length = Tvu.length) && (ru.zip Tvu).all fun p => decide (p.1 ≤ p.2)

/-- With `Tv = T_{v,·,·}`: `Tv` has one entry for each row of `D`, and for each vertex `u` its
entry `T_{v,u,·}` passes `lePair` with the row of `u`. -/
private def leRow (D : List (List ℕ)) (Tv : List (List ℕ)) : Bool :=
  decide (D.length = Tv.length) && (D.zip Tv).all fun p => lePair p.1 p.2

/-- A vertex with row `r` and center `a`: `a` is one of the centers `F`, and the entry of `r` at
position `a`, read as `0` past the end of `r`, is at most `B`. -/
private def assignCell (F : List ℕ) (B a : ℕ) (r : List ℕ) : Bool :=
  F.any (fun f => decide (a = f)) && decide (r.getD a 0 ≤ B)

/-- `A` has one entry `a` for each row `r` of `D`, and each such pair passes `assignCell`. -/
private def assignOk (F : List ℕ) (B : ℕ) (A : List ℕ) (D : List (List ℕ)) : Bool :=
  decide (A.length = D.length) && (A.zip D).all fun p => assignCell F B p.1 p.2

/-- The check of a certificate against a decoded instance. -/
private def check (i : KCenterInstance) (C : Certificate) : Bool :=
  i.1.all oneZero && i.1.all (symRow i.1) && sumsOk i.1 C.2.2 && C.2.2.all (leRow i.1) &&
    decide (0 < i.2.1) && decide (i.2.1 ≤ i.1.length) && decide (0 < i.2.2) &&
    decide (C.1.length ≤ i.2.1) && C.1.all (fun f => decide (f < i.1.length)) &&
    assignOk C.1 i.2.2 C.2.1 i.1

/-- **Soundness.** A passing certificate gives a well-formed, feasible instance. -/
private theorem check_sound {i : KCenterInstance} {C : Certificate} (h : check i C = true) :
    WellFormed i ∧ KCenterFeasible i := by
  obtain ⟨D, k, B⟩ := i
  obtain ⟨F, A, T⟩ := C
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hz, hs⟩, hsum⟩, hle⟩, hk0⟩, hkN⟩, hB0⟩, hFk⟩, hFN⟩, hA⟩ := h
  -- The facts of the check, position by position.
  have hS : ∀ u < D.length, (D.getD u []).length = D.length ∧ ∀ v < D.length, ∀ w < D.length,
      (D.getD u []).getD w 0 = 0 → (D.getD v []).getD w 0 = (D.getD u []).getD v 0 := by
    intro u hu
    obtain ⟨hl, h₁⟩ := (zip_all_iff 0 [] _).mp ((all_iff_getD [] _).mp hs u hu)
    refine ⟨hl, fun v hv w hw h0 => ?_⟩
    obtain ⟨-, h₂⟩ := (zip_all_iff 0 0 _).mp (h₁ v (hl ▸ hv))
    have h₃ := h₂ w (hl ▸ hw)
    simp only [symCell, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at h₃
    exact h₃.resolve_left (not_not.mpr h0)
  have hZ : ∀ u < D.length, ∃ z < D.length, ∀ v < D.length,
      ((D.getD u []).getD v 0 = 0 ↔ v = z) := by
    intro u hu
    have h₁ := (all_iff_getD [] _).mp hz u hu
    simp only [oneZero, decide_eq_true_eq, count_zero_eq_one_iff] at h₁
    rwa [(hS u hu).1] at h₁
  obtain ⟨hTl, hT⟩ := (zip_all_iff [] [] _).mp hsum
  have hsums : ∀ v < D.length, ∀ u < D.length, ∀ w < D.length,
      (D.getD v []).getD u 0 + (D.getD v []).getD w 0 = ((T.getD v []).getD u []).getD w 0 := by
    intro v hv u hu w hw
    obtain ⟨hl₁, h₁⟩ := (zip_all_iff 0 [] _).mp (hT v hv)
    have hu' : u < (D.getD v []).length := by rw [(hS v hv).1]; exact hu
    have hw' : w < (D.getD v []).length := by rw [(hS v hv).1]; exact hw
    obtain ⟨-, h₂⟩ := (zip_all_iff 0 0 _).mp (h₁ u hu')
    simpa using h₂ w hw'
  have hL : ∀ v < D.length, ∀ u < D.length, ∀ w < D.length,
      (D.getD u []).getD w 0 ≤ ((T.getD v []).getD u []).getD w 0 := by
    intro v hv u hu w hw
    obtain ⟨-, h₁⟩ := (zip_all_iff [] [] _).mp ((all_iff_getD [] _).mp hle v (hTl ▸ hv))
    obtain ⟨-, h₂⟩ := (zip_all_iff 0 0 _).mp (h₁ u hu)
    have hw' : w < (D.getD u []).length := by rw [(hS u hu).1]; exact hw
    simpa using h₂ w hw'
  -- Zeros on the diagonal only, symmetry and the triangle inequality.
  have hdiag : ∀ u < D.length, ∀ v < D.length, ((D.getD u []).getD v 0 = 0 ↔ u = v) := by
    intro u hu v hv
    obtain ⟨z, hz', hz⟩ := hZ u hu
    have h0 := (hS u hu).2 u hu z hz' ((hz z hz').mpr rfl)
    have hzu : u = z := (hz u hu).mp (h0.symm.trans ((hz z hz').mpr rfl))
    rw [hz v hv, ← hzu, eq_comm]
  have hsymm : ∀ u < D.length, ∀ v < D.length,
      (D.getD u []).getD v 0 = (D.getD v []).getD u 0 := by
    intro u hu v hv
    exact ((hS u hu).2 v hv u hu ((hdiag u hu u hu).mpr rfl)).symm
  have hrow0 : (D.getD 0 []).length = D.length := (hS 0 (by omega)).1
  refine ⟨⟨fun r hr r' hr' => ?_, fun r hr => ?_, hdiag, hsymm, fun u hu v hv w hw => ?_,
    hk0, hkN, hB0⟩, F.dedup, List.nodup_dedup F, (List.dedup_sublist F).length_le.trans hFk,
    fun f hf => ?_, A, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hr'
    rw [← List.getD_eq_getElem _ [] hu, ← List.getD_eq_getElem _ [] hv, (hS u hu).1,
      (hS v hv).1]
  · obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hr
    rw [← List.getD_eq_getElem _ [] hu]
    exact (hS u hu).1
  · change (D.getD u []).getD w 0 ≤ (D.getD u []).getD v 0 + (D.getD v []).getD w 0
    rw [hsymm u hu v hv, hsums v hv u hu w hw]
    exact hL v hv u hu w hw
  · rw [hrow0]
    exact (List.all_eq_true.mp hFN f (List.mem_dedup.mp hf)) |> decide_eq_true_iff.mp
  · obtain ⟨hAl, h₁⟩ := (zip_all_iff 0 [] _).mp hA
    refine ⟨hAl, fun c hc => ?_⟩
    have h₂ := h₁ c (hAl ▸ hc)
    simp only [assignCell, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h₂
    obtain ⟨⟨f, hf, rfl⟩, hB⟩ := h₂
    exact ⟨List.mem_dedup.mpr hf, hB⟩

/-- The table of the sums `T_{v,u,w} = d(v, u) + d(v, w)` of a matrix `D`, where `u` and `w` run
over the positions of row `v`. -/
private def sumsOf (D : List (List ℕ)) : List (List (List ℕ)) :=
  D.map fun rv => rv.map fun e => rv.map (e + ·)

-- Mathlib's `List.getD_map` with the default `[]`, stated for `rw`, which cannot match that
-- default with `List.getD_map` itself.
private theorem getD_sumsOf (D : List (List ℕ)) (v : ℕ) :
    (sumsOf D).getD v [] = (D.getD v []).map fun e => (D.getD v []).map (e + ·) :=
  List.getD_map D [] _

private theorem getD_map_add (r : List ℕ) (a : ℕ) {w : ℕ} (hw : w < r.length) :
    (r.map (a + ·)).getD w 0 = a + r.getD w 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa using hw), List.getElem_map,
    List.getD_eq_getElem _ _ hw]

private theorem getD_map_sums (r : List ℕ) {u : ℕ} (hu : u < r.length) :
    (r.map fun e => r.map (e + ·)).getD u [] = r.map (r.getD u 0 + ·) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_map,
    List.getD_eq_getElem _ _ hu]

-- The sums of a matrix pass the check of the sums.
private theorem sumsOk_sumsOf (D : List (List ℕ)) : sumsOk D (sumsOf D) = true := by
  refine (zip_all_iff [] [] _).mpr ⟨by simp [sumsOf], fun v _ => ?_⟩
  rw [getD_sumsOf]
  refine (zip_all_iff 0 [] _).mpr ⟨by simp, fun u hu => ?_⟩
  rw [getD_map_sums _ hu]
  refine (zip_all_iff 0 0 _).mpr ⟨by simp, fun w hw => ?_⟩
  rw [getD_map_add _ _ hw]
  simp

/-- **Completeness.** A well-formed instance passes the certificate made of a list `fs` of at most
`k` centers below `N`, a list `as` that assigns each vertex `c` a center in `fs` within distance
`B`, and the table of sums. -/
private theorem check_complete {i : KCenterInstance} (hw : WellFormed i) {fs as : List ℕ}
    (hfs : fs.length ≤ i.2.1) (hfN : ∀ f ∈ fs, f < (i.1.getD 0 []).length)
    (has : as.length = i.1.length)
    (hc : ∀ c < i.1.length, as.getD c 0 ∈ fs ∧ (i.1.getD c []).getD (as.getD c 0) 0 ≤ i.2.2) :
    check i (fs, as, sumsOf i.1) = true := by
  obtain ⟨D, k, B⟩ := i
  obtain ⟨-, hsq, hdiag, hsymm, htri, hk0, hkN, hB0⟩ := hw
  dsimp only at hfs hfN has hc hdiag hsymm htri hk0 hkN hB0 hsq ⊢
  simp only [distance] at hdiag hsymm htri
  have hrow : ∀ u < D.length, (D.getD u []).length = D.length := fun u hu =>
    hsq _ (List.getD_eq_getElem D [] hu ▸ List.getElem_mem hu)
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, sumsOk_sumsOf D⟩, ?_⟩, hk0⟩, hkN⟩, hB0⟩, hfs⟩, ?_⟩, ?_⟩
  · refine (all_iff_getD [] _).mpr fun u hu => ?_
    simp only [oneZero, decide_eq_true_eq, count_zero_eq_one_iff, hrow u hu]
    exact ⟨u, hu, fun v hv => by rw [hdiag u hu v hv, eq_comm]⟩
  · refine (all_iff_getD [] _).mpr fun u hu => (zip_all_iff 0 [] _).mpr ⟨hrow u hu, ?_⟩
    intro v hv
    rw [hrow u hu] at hv
    refine (zip_all_iff 0 0 _).mpr ⟨by rw [hrow u hu, hrow v hv], fun w hw => ?_⟩
    rw [hrow u hu] at hw
    simp only [symCell, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq]
    by_cases h0 : (D.getD u []).getD w 0 = 0
    · obtain rfl := (hdiag u hu w hw).mp h0
      exact Or.inr (hsymm v hv u hu)
    · exact Or.inl h0
  · refine (all_iff_getD [] _).mpr fun v hv => ?_
    have hv' : v < D.length := by simpa [sumsOf] using hv
    rw [getD_sumsOf]
    refine (zip_all_iff [] [] _).mpr ⟨by rw [List.length_map, hrow v hv'], fun u hu => ?_⟩
    rw [getD_map_sums _ (by rw [hrow v hv']; exact hu)]
    refine (zip_all_iff 0 0 _).mpr
      ⟨by rw [List.length_map, hrow u hu, hrow v hv'], fun w hw => ?_⟩
    rw [hrow u hu] at hw
    rw [getD_map_add _ _ (by rw [hrow v hv']; exact hw)]
    simp only [decide_eq_true_eq]
    rw [← hsymm u hu v hv']
    exact htri u hu v hv' w hw
  · have hN : 0 < D.length := by omega
    refine List.all_eq_true.mpr fun f hf => decide_eq_true ?_
    have := hfN f hf
    rwa [hrow 0 hN] at this
  · refine (zip_all_iff 0 [] _).mpr ⟨has, fun c hc' => ?_⟩
    rw [has] at hc'
    obtain ⟨hm, hB⟩ := hc c hc'
    simp only [assignCell, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
    exact ⟨⟨_, hm, rfl⟩, hB⟩

/-! ### The check on raw bit strings -/

-- The raw checks, the lemmas that read them on decoded inputs, `checkRaw_eq` and `polyCheckRaw`
-- follow the pattern of the private `relationOkRaw_eq`, `atomOkRaw_eq`, `checkRaw_eq` and
-- `polyCheckRaw` of `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, applied to
-- this problem's checks.

open Cslib.Complexity.PolynomialEncoding.StreamScan (blocks blocks_frame polyBlocks)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)

-- Adapted from the private `decodeNat_eq_of_decode` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem decodeNat_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem isEmpty_of_decode {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    p.isEmpty = decide (n = 0) := by
  rw [← decodeNat_of_decode h, Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_iff,
    decodeNat_eq_zero_iff]

-- `zeroBits` is `Cslib.Complexity.PolynomialEncoding.StreamScan.marks` with a mark that depends
-- on whether the payload is empty, and the proof of `zeroBits_frames` adapts that of
-- `Cslib.Complexity.PolynomialEncoding.StreamScan.marks_frames`.
/-- One `true` for each complete frame with an empty payload; on the encoding of a row, one for
each zero entry. -/
private def zeroBits : List Bool → List Bool :=
  blocks [] (fun _ => []) (fun o => if o.isNone then [true] else [])

private theorem zeroBits_frames (ps : List (List Bool)) :
    zeroBits (ps.map delimit).flatten = List.replicate (ps.countP List.isEmpty) true := by
  induction ps with
  | nil => simp [zeroBits]
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold zeroBits at ih ⊢
    rw [blocks_frame, ih]
    have he : p.flatMap (fun _ => ([] : List Bool)) = [] := by induction p <;> simp_all
    cases p with
    | nil => simp [List.replicate_succ]
    | cons b p => simp [he]

/-- `oneZero` on a raw row `r`, read on `delimit c ++ r`. -/
private def oneZeroRaw (_ r : List Bool) : Bool :=
  (zeroBits r).headD false && (zeroBits r).tail.isEmpty

private theorem oneZeroRaw_eq (c : List Bool) {r : List Bool} {row : List ℕ}
    (h : bitDecode (α := List ℕ) r = some row) : oneZeroRaw c r = oneZero row := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  have hc : (bs.map decodeNat).count 0 = bs.countP List.isEmpty := by
    rw [List.count_eq_countP, List.countP_map]
    congr 1
    funext p
    rw [Function.comp_apply, Bool.eq_iff_iff, beq_iff_eq, decodeNat_eq_zero_iff,
      List.isEmpty_iff]
  rw [oneZeroRaw, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, zeroBits_frames,
    oneZero, hc]
  generalize bs.countP List.isEmpty = n
  rcases n with _ | _ | n <;> simp [List.replicate_succ]

/-- `symCell` on raw entries, read on `delimit e ++ delimit a ++ b`. -/
private def symCellRaw (e a b : List Bool) : Bool :=
  !a.isEmpty || decide (decodeNat b = decodeNat e)

/-- `symPair` on raw rows, read on `delimit ru ++ delimit e ++ rv`. -/
private def symPairRaw (ru e rv : List Bool) : Bool := all2 symCellRaw e ru rv

/-- `symRow` on a raw matrix and row, read on `delimit D ++ ru`. -/
private def symRowRaw (D ru : List Bool) : Bool := all2 symPairRaw ru ru D

private theorem symRowRaw_eq {Dr ru : List Bool} {D : List (List ℕ)} {r : List ℕ}
    (hD : bitDecode Dr = some D) (hru : bitDecode ru = some r) :
    symRowRaw Dr ru = symRow D r := by
  unfold symRowRaw symRow
  refine all2_decode hru hD fun e rv e' r' he hrv => ?_
  unfold symPairRaw symPair
  refine all2_decode hru hrv fun a b a' b' ha hb => ?_
  rw [symCellRaw, symCell, isEmpty_of_decode ha, decodeNat_of_decode hb,
    decodeNat_of_decode he]

-- `ssInput` and `sumCellRaw_eq` follow the private `guardSS` and `guard_iff` of
-- `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`.
/-- The encoding of the SUBSET-SUM instance whose numbers are the values of `e` and `b` and whose
target is the value of `t`, each payload made canonical first. -/
private def ssInput (e b t : List Bool) : List Bool :=
  delimit (normalizeNat t) ++ (delimit (normalizeNat e) ++ delimit (normalizeNat b))

/-- `e + b = t` on raw entries, decided by the SUBSET-SUM verifier with the mask selecting both
numbers; read on `delimit e ++ delimit b ++ t`. -/
private def sumCellRaw (e b t : List Bool) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck (ssInput e b t) [true, true]

private theorem sumCellRaw_eq (e b t : List Bool) :
    sumCellRaw e b t = decide (decodeNat e + decodeNat b = decodeNat t) := by
  have hx : ssInput e b t =
      Cslib.Complexity.Karp.encodeSS [decodeNat e, decodeNat b] (decodeNat t) := by
    simp only [ssInput, Cslib.Complexity.Karp.encodeSS, normalizeNat_eq_encode_decode,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [Bool.eq_iff_iff, sumCellRaw, hx, Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    decide_eq_true_iff]
  simp [Cslib.Complexity.Karp.SSVerify.pick]

/-- `sumPair` on raw rows, read on `delimit rv ++ delimit e ++ Tvu`. -/
private def sumPairRaw (rv e Tvu : List Bool) : Bool := all2 sumCellRaw e rv Tvu

/-- `sumRow` on raw data, read on `delimit c ++ delimit rv ++ Tv`. -/
private def sumRowRaw (_ rv Tv : List Bool) : Bool := all2 sumPairRaw rv rv Tv

private theorem sumsOkRaw_eq {Dr Tr : List Bool} {D : List (List ℕ)}
    {T : List (List (List ℕ))} (hD : bitDecode Dr = some D) (hT : bitDecode Tr = some T) :
    all2 sumRowRaw [] Dr Tr = sumsOk D T := by
  unfold sumsOk
  refine all2_decode hD hT fun rv Tv r Tv' hrv hTv => ?_
  unfold sumRowRaw sumRow
  refine all2_decode hrv hTv fun e Tvu e' Tvu' he hTvu => ?_
  unfold sumPairRaw sumPair
  refine all2_decode (Q := fun b t => decide (e' + b = t)) hrv hTvu fun b t b' t' hb ht => ?_
  rw [sumCellRaw_eq, decodeNat_of_decode he, decodeNat_of_decode hb, decodeNat_of_decode ht]

/-- `d(u, w) ≤ T_{v,u,w}` on raw entries, read on `delimit c ++ delimit a ++ t`. -/
private def leCellRaw (_ a t : List Bool) : Bool := !decide (decodeNat t < decodeNat a)

/-- `lePair` on raw data, read on `delimit c ++ delimit ru ++ Tvu`. -/
private def lePairRaw (_ ru Tvu : List Bool) : Bool := all2 leCellRaw [] ru Tvu

/-- `leRow` on raw data, read on `delimit D ++ Tv`. -/
private def leRowRaw (D Tv : List Bool) : Bool := all2 lePairRaw [] D Tv

private theorem leRowRaw_eq {Dr Tv : List Bool} {D : List (List ℕ)} {Tv' : List (List ℕ)}
    (hD : bitDecode Dr = some D) (hTv : bitDecode Tv = some Tv') :
    leRowRaw Dr Tv = leRow D Tv' := by
  unfold leRowRaw leRow
  refine all2_decode hD hTv fun ru Tvu r Tvu' hru hTvu => ?_
  unfold lePairRaw lePair
  refine all2_decode hru hTvu fun a t a' t' ha ht => ?_
  rw [leCellRaw, decodeNat_of_decode ha, decodeNat_of_decode ht, ← decide_not]
  exact decide_eq_decide.mpr Nat.not_lt

/-- Equal binary values, read on `delimit a ++ f`. -/
private def eqRaw (a f : List Bool) : Bool := decide (decodeNat a = decodeNat f)

/-- `assignCell` on raw data, read on `delimit (delimit F ++ B) ++ delimit a ++ r`. -/
private def assignCellRaw (c a r : List Bool) : Bool :=
  anyF eqRaw a (firstFrame c) && !decide (decodeNat (afterFrame c) < decodeNat (frameAt a r))

private theorem frameAt_eq_nil {r a : List Bool} {r' : List ℕ}
    (hr : bitDecode (α := List ℕ) r = some r') (h : r'.length ≤ decodeNat a) :
    frameAt a r = [] := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at hr
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hr
  rw [List.length_map] at h
  simp only [frameAt, hb]
  exact List.getD_eq_default _ _ h

private theorem decodeNat_frameAt {r a : List Bool} {r' : List ℕ} {a' : ℕ}
    (hr : bitDecode (α := List ℕ) r = some r') (ha : bitDecode (α := ℕ) a = some a') :
    decodeNat (frameAt a r) = r'.getD a' 0 := by
  rw [← decodeNat_of_decode ha]
  by_cases hlt : decodeNat a < r'.length
  · rw [decodeNat_of_decode (frameAt_decode hr hlt), List.getD_eq_getElem _ _ hlt]
  · rw [frameAt_eq_nil hr (Nat.le_of_not_lt hlt), List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
    rfl

private theorem assignOkRaw_eq {Fr Br Ar Dr : List Bool} {F A : List ℕ} {D : List (List ℕ)}
    (hF : bitDecode Fr = some F) (hA : bitDecode Ar = some A) (hD : bitDecode Dr = some D) :
    all2 assignCellRaw (delimit Fr ++ Br) Ar Dr = assignOk F (decodeNat Br) A D := by
  unfold assignOk
  refine all2_decode hA hD fun a r a' r' ha hr => ?_
  rw [assignCellRaw, firstFrame_delimit, afterFrame_delimit, assignCell,
    decodeNat_frameAt hr ha, anyF_decode hF fun b f hb => by
      rw [eqRaw, decodeNat_of_decode ha, decodeNat_of_decode hb]]
  rw [← decide_not]
  congr 1
  exact decide_eq_decide.mpr Nat.not_lt

/-- The check on a raw instance `x = delimit D ++ delimit k ++ B` and a raw certificate
`w = delimit F ++ delimit A ++ T`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF oneZeroRaw [] (firstFrame x) && allF symRowRaw (firstFrame x) (firstFrame x) &&
    all2 sumRowRaw [] (firstFrame x) (afterFrame (afterFrame w)) &&
    allF leRowRaw (firstFrame x) (afterFrame (afterFrame w)) &&
    !(firstFrame (afterFrame x)).isEmpty &&
    (frameLt (firstFrame (afterFrame x)) (firstFrame x) ||
      frameCountEq (firstFrame (afterFrame x)) (firstFrame x)) &&
    !(afterFrame (afterFrame x)).isEmpty &&
    !frameLt (firstFrame (afterFrame x)) (firstFrame w) &&
    allF (fun D f => frameLt f D) (firstFrame x) (firstFrame w) &&
    all2 assignCellRaw (delimit (firstFrame w) ++ afterFrame (afterFrame x))
      (firstFrame (afterFrame w)) (firstFrame x)

-- `verify`, `verify_of_decode`, `verify_of_decode_none_left` and `verify_of_decode_none_right`
-- are adapted from the private declarations of the same names of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, and the proof of
-- `metricKCenter_mem_NP` follows that module's `conjunctiveBooleanQuery_mem_NP`.
/-- **The verifier.** The instance and the certificate decode, and the raw check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := KCenterInstance) q.1).isSome && (bitDecode (α := Certificate) q.2).isSome &&
    checkRaw q.1 q.2

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : KCenterInstance} {C : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) : checkRaw x w = check i C := by
  obtain ⟨D, k, B⟩ := i
  obtain ⟨F, A, T⟩ := C
  obtain ⟨hD, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hK, hB⟩ := decode_pair_fields hx₁
  obtain ⟨hF, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hA, hT⟩ := decode_pair_fields hw₁
  have hk := decodeNat_of_decode hK
  have hb := decodeNat_of_decode hB
  simp only [checkRaw, check]
  rw [allF_decode hD fun r row hr => oneZeroRaw_eq [] hr,
    allF_decode hD fun r row hr => symRowRaw_eq hD hr, sumsOkRaw_eq hD hT,
    allF_decode hT fun t Tv ht => leRowRaw_eq hD ht, isEmpty_of_decode hK,
    isEmpty_of_decode hB, frameLt_decode hD, frameCountEq_decode hD, frameLt_decode hF,
    allF_decode hF fun f f' hf => by rw [frameLt_decode hD, decodeNat_of_decode hf],
    assignOkRaw_eq hF hA hD, hk, hb]
  have e₁ : (!decide (k = 0)) = decide (0 < k) := by
    rw [← decide_not]; exact decide_eq_decide.mpr (by omega)
  have e₂ : (decide (k < D.length) || decide (D.length = k)) = decide (k ≤ D.length) := by
    rw [← Bool.decide_or]; exact decide_eq_decide.mpr (by omega)
  have e₃ : (!decide (B = 0)) = decide (0 < B) := by
    rw [← decide_not]; exact decide_eq_decide.mpr (by omega)
  have e₄ : (!decide (k < F.length)) = decide (F.length ≤ k) := by
    rw [← decide_not]; exact decide_eq_decide.mpr (by omega)
  rw [e₁, e₂, e₃, e₄]

private theorem verify_of_decode {x w : List Bool} {i : KCenterInstance} {C : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) : verify (x, w) = check i C := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := KCenterInstance) x = none) (w : List Bool) : verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit polyPair)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hnil := polyConst ([] : List Bool)
  have hZ : IsPolyTime zeroBits := polyBlocks _ _ _
  have hZero : IsPolyTime fun s => oneZeroRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyHead (hA.comp hZ)) (((hA.comp hZ).comp polyTail).comp polyIsEmpty)
  have hSymCell : IsPolyTime fun s => symCellRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNotB ((hA.comp hF).comp polyIsEmpty)) (polyNatEq (hA.comp hA) hF)
  have hSymPair : IsPolyTime fun s => symPairRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAll2 hSymCell (hA.comp hF) hF (hA.comp hA)
  have hSymRow : IsPolyTime fun s => symRowRaw (firstFrame s) (afterFrame s) :=
    polyAll2 hSymPair hA hA hF
  have hNorm := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hSS : IsPolyTime fun s => ssInput (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAppend (((hA.comp hA).comp hNorm).comp polyDelimit)
      (polyAppend ((hF.comp hNorm).comp polyDelimit)
        (((hA.comp hF).comp hNorm).comp polyDelimit))
  have hSumCell : IsPolyTime fun s => sumCellRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    (polyPair hSS (polyConst [true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  have hSumPair : IsPolyTime fun s => sumPairRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAll2 hSumCell (hA.comp hF) hF (hA.comp hA)
  have hSumRow : IsPolyTime fun s => sumRowRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAll2 hSumPair (hA.comp hF) (hA.comp hF) (hA.comp hA)
  have hLeCell : IsPolyTime fun s => leCellRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNotB (polyNatLt (hA.comp hA) (hA.comp hF))
  have hLePair : IsPolyTime fun s => lePairRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAll2 hLeCell hnil (hA.comp hF) (hA.comp hA)
  have hLeRow : IsPolyTime fun s => leRowRaw (firstFrame s) (afterFrame s) :=
    polyAll2 hLePair hnil hF hA
  have hEq : IsPolyTime fun s => eqRaw (firstFrame s) (afterFrame s) := polyNatEq hF hA
  have hAssign : IsPolyTime fun s => assignCellRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyAnyF hEq (hA.comp hF) (hF.comp hF))
      (polyNotB (polyNatLt (hF.comp hA) (polyFrameAt (hA.comp hF) (hA.comp hA))))
  have hLt : IsPolyTime fun s => (fun D f => frameLt f D) (firstFrame s) (afterFrame s) :=
    polyFrameLt hA hF
  have hD := hX.comp hF
  have hK := (hX.comp hA).comp hF
  have hB := (hX.comp hA).comp hA
  have hFw := hW.comp hF
  have hAw := (hW.comp hA).comp hF
  have hT := (hW.comp hA).comp hA
  have c₁ := combine Bool.and (polyAllF hZero hnil hD) (polyAllF hSymRow hD hD)
  have c₂ := combine Bool.and c₁ (polyAll2 hSumRow hnil hD hT)
  have c₃ := combine Bool.and c₂ (polyAllF hLeRow hD hT)
  have c₄ := combine Bool.and c₃ (polyNotB (hK.comp polyIsEmpty))
  have c₅ := combine Bool.and c₄ (combine Bool.or (polyFrameLt hK hD) (polyFrameCountEq hK hD))
  have c₆ := combine Bool.and c₅ (polyNotB (hB.comp polyIsEmpty))
  have c₇ := combine Bool.and c₆ (polyNotB (polyFrameLt hK hFw))
  have c₈ := combine Bool.and c₇ (polyAllF (P := fun D f => frameLt f D) hLt hD hFw)
  exact combine Bool.and c₈ (polyAll2 hAssign (polyPack hFw hB) hAw hD)

-- Adapted from the private `polyVerify` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
/-- **The verifier takes polynomial time.** -/
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable KCenterInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_list (polyDecodable_list (polyDecodable_list polyDecodable_nat))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

-- Adapted from the private `size_decodeNat_le` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

-- The sizes of the entries of a decoded row add up to at most the length of its encoding. The
-- proof adapts that of `Cslib.Complexity.PolynomialEncoding.FrameLoop.sum_le_of_decode`, which
-- does not apply here: an entry's size can exceed the length of its payload by one.
private theorem sum_size_le {r : List Bool} {row : List ℕ}
    (h : bitDecode (α := List ℕ) r = some row) : (row.map Nat.size).sum ≤ r.length := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  clear h hb
  induction bs with
  | nil => simp
  | cons p bs ih =>
    have := size_decodeNat_le p
    rw [List.map_cons, List.map_cons, List.sum_cons, List.map_cons, List.flatten_cons,
      List.length_append, length_delimit]
    omega

-- A list whose entries have encodings of at most `M` bits each has an encoding of at most
-- `|l| (2 M + 1)` bits. Adapted from
-- `Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le` of
-- `CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds`, which states it for lists of
-- naturals, with the same induction; the private `list_encode_le` of
-- `CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.Certificate` states
-- the same bound.
private theorem length_bitEncode_list_le {α : Type} [BitstringEncoding α] (l : List α) (M : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ M) :
    (bitEncode l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil =>
    change ([] : List Bool).length ≤ _
    exact Nat.zero_le _
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

-- The private `size_add_le` of `CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership`
-- bounds the same size by `a.size + b.size + 1`.
private theorem size_add_le {a b n : ℕ} (ha : a.size ≤ n) (hb : b.size ≤ n) :
    (a + b).size ≤ n + 1 := by
  rw [Nat.size_le] at ha hb ⊢
  rw [pow_succ]
  omega

/-- **The certificate is short.** On an encoding `x` of a well-formed instance with `N` vertices,
the certificate made of a list `fs` of at most `k` centers below `N`, a list `as` that assigns each
vertex a center in `fs`, and the table of sums is at most `12 (|x| + 1)⁴` bits long. -/
private theorem length_certificate_le {x : List Bool} {i : KCenterInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {fs as : List ℕ}
    (hfs : fs.length ≤ i.2.1) (hfN : ∀ f ∈ fs, f < (i.1.getD 0 []).length)
    (has : as.length = i.1.length) (hc : ∀ c < i.1.length, as.getD c 0 ∈ fs) :
    (bitEncode ((fs, as, sumsOf i.1) : Certificate)).length ≤ 12 * (x.length + 1) ^ 4 := by
  obtain ⟨D, k, B⟩ := i
  obtain ⟨-, hsq, -, -, -, hk0, hkN, -⟩ := hw
  dsimp only at hfs hfN has hc hsq hk0 hkN ⊢
  have hN : D.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hx
  have h0 : 0 < D.length := by omega
  have hrow0 : (D.getD 0 []).length = D.length :=
    hsq _ (List.getD_eq_getElem D [] h0 ▸ List.getElem_mem h0)
  -- Every entry has at most `|x|` bits.
  obtain ⟨Dp, r, hxe, hDp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have hsum := sum_le_of_decode (fun row => (row.map Nat.size).sum)
    (fun b a hb => sum_size_le hb) hDp
  have hDpx : Dp.length ≤ x.length := by
    rw [hxe]
    simp only [List.length_append, length_delimit]
    omega
  have hent : ∀ row ∈ D, ∀ e ∈ row, e.size ≤ x.length := by
    intro row hrow e he
    have h₁ : e.size ≤ (row.map Nat.size).sum := List.le_sum_of_mem (List.mem_map_of_mem he)
    have h₂ : (row.map Nat.size).sum ≤ (D.map fun row => (row.map Nat.size).sum).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := fun row => (row.map Nat.size).sum) hrow)
    omega
  -- The three parts.
  have hfs' : fs.length ≤ D.length := by omega
  have hF : (bitEncode fs).length ≤ D.length * (2 * D.length + 1) :=
    Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le fs D.length
      hfs' fun f hf => hrow0 ▸ hfN f hf
  have hA : (bitEncode as).length ≤ D.length * (2 * D.length + 1) := by
    refine Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le as D.length
      has.le fun a ha => ?_
    obtain ⟨c, hc', rfl⟩ := List.mem_iff_getElem.mp ha
    rw [← List.getD_eq_getElem _ 0 hc', ← hrow0]
    exact hfN _ (hc c (has ▸ hc'))
  set n := x.length
  set N := D.length
  have h₃ : ∀ rv ∈ D, ∀ e ∈ rv,
      (bitEncode (rv.map (e + ·))).length ≤ N * (2 * (n + 1) + 1) := by
    intro rv hrv e he
    have hl : rv.length = N := hsq rv hrv
    have := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le (rv.map (e + ·))
      (n + 1) fun t ht => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
        exact size_add_le (hent rv hrv e he) (hent rv hrv b hb)
    rwa [List.length_map, hl] at this
  have h₂ : ∀ rv ∈ D, (bitEncode (rv.map fun e => rv.map (e + ·))).length ≤
      N * (2 * (N * (2 * (n + 1) + 1)) + 1) := by
    intro rv hrv
    have hl : rv.length = N := hsq rv hrv
    have := length_bitEncode_list_le (rv.map fun e => rv.map (e + ·))
      (N * (2 * (n + 1) + 1)) fun Tvu hTvu => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hTvu
        exact h₃ rv hrv e he
    rwa [List.length_map, hl] at this
  have hTl : (sumsOf D).length = N := by simp [sumsOf, N]
  have hT : (bitEncode (sumsOf D)).length ≤
      N * (2 * (N * (2 * (N * (2 * (n + 1) + 1)) + 1)) + 1) := by
    have := length_bitEncode_list_le (sumsOf D) (N * (2 * (N * (2 * (n + 1) + 1)) + 1))
      fun Tv hTv => by
        simp only [sumsOf, List.mem_map] at hTv
        obtain ⟨rv, hrv, rfl⟩ := hTv
        exact h₂ rv hrv
    rwa [hTl] at this
  change (delimit (bitEncode fs) ++ (delimit (bitEncode as) ++ bitEncode (sumsOf D))).length ≤ _
  simp only [List.length_append, length_delimit]
  have h₁ : N * (2 * N + 1) ≤ n * (2 * n + 1) := by gcongr
  have h₂ : N * (2 * (N * (2 * (N * (2 * (n + 1) + 1)) + 1)) + 1) ≤
      n * (2 * (n * (2 * (n * (2 * (n + 1) + 1)) + 1)) + 1) := by gcongr
  nlinarith

-- The proof follows `conjunctiveBooleanQuery_mem_NP` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
/-- **METRIC K-CENTER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem metricKCenter_mem_NP :
    metricKCenterDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 12 * (Polynomial.X + 1) ^ 4, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := KCenterInstance) x with
  | none =>
    simp [metricKCenterDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [metricKCenterDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, fs, -, hfs, hfN, as, has, hc⟩
      refine ⟨bitEncode ((fs, as, sumsOf i.1) : Certificate), ?_, ?_⟩
      · simpa using length_certificate_le hx hw hfs hfN has fun c hc' => (hc c hc').1
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hfs hfN has hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some C =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MetricKCenter
