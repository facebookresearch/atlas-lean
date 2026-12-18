/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PERMUTATION GENERATION belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [MS6] PERMUTATION GENERATION.
-/
module

public import CSLibExt.Complexity.NPComplete.PermutationGenerationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# PERMUTATION GENERATION belongs to NP

A certificate is a triple `(n, U, R)`: the number `n = N` in binary, the index list
`U = [0, ..., N - 1]`, and one record `(b, a)` per subset, the images of `0, ..., N - 1` before and
after the factor of that subset. The check `check i c` asks that `N = n`; that `U` has `N`
entries, each below the next and the last below `n`, so that `U` is the index list; that `σ` and
every list `a` have `N` entries below `N` and contain every index, so that they are permutations
of the indices; that there is at least one subset and every subset element is below `N`; that
there are as many records as subsets; that at every position `x` of every record `(b, a)` of a
subset `S`, either `b x ∈ S` or `a x = b x`; and that the records chain from `U` to `σ`: the first
`b` is `U`, each `a` is the next `b`, and the last `a` is `σ`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance and the
  factors `a ∘ b⁻¹` of its records, which fix every element outside their subsets and whose
  product is `σ`. A well-formed instance with such factors passes the certificate whose records
  are the images after the first `k` factors and after the first `k + 1`; on an encoding `x` it
  has at most `16 (|x| + 1)³` bits (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`.
* `permutationGeneration_mem_NP`: PERMUTATION GENERATION belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PermutationGeneration

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### The check on decoded instances -/

/-- A record: the images of `0, ..., N - 1` before and after one factor. -/
private abbrev Rec := List ℕ × List ℕ
/-- The certificate: `N` in binary, the index list and one record per subset. -/
private abbrev Certificate := ℕ × List ℕ × List Rec

/-- `p` has as many entries as `σ`, each below that length, and contains every element of `U`. -/
private def permOk (σ U p : List ℕ) : Bool :=
  decide (p.length = σ.length) && p.all (fun e => decide (e < σ.length)) &&
    U.all fun u => p.any fun e => decide (e = u)

/-- At every position `x`, either `b x ∈ S` or `a x = b x`. -/
private def stepOk (S b a : List ℕ) : Bool :=
  decide (b.length = a.length) &&
    (b.zip a).all fun q => S.any (fun s => decide (s = q.1)) || decide (q.2 = q.1)

/-- The record of a subset `S`: its list `a` is a permutation and its step stays in `S`. -/
private def recOk (σ U S : List ℕ) (r : Rec) : Bool := permOk σ U r.2 && stepOk S r.1 r.2

/-- The records chain: each `a` is the next `b`, and the last `a` is `σ`. -/
private def linked (σ : List ℕ) : List Rec → Bool
  | [] => false
  | [r] => decide (r.2 = σ)
  | r :: r' :: R => decide (r.2 = r'.1) && linked σ (r' :: R)

/-- Every entry of `U` is below the next, and the last is below `n`. -/
private def rangeOk (n : ℕ) (U : List ℕ) : Bool :=
  decide (U.length = (U.tail ++ [n]).length) &&
    (U.zip (U.tail ++ [n])).all fun q => decide (q.1 < q.2)

/-- The check of a certificate against a decoded instance. -/
private def check (i : PermutationGenerationInstance) (c : Certificate) : Bool :=
  decide (i.1.length = c.1) && decide (c.2.1.length = i.1.length) && rangeOk c.1 c.2.1 &&
    permOk i.1 c.2.1 i.1 && decide (0 < i.2.length) &&
    i.2.all (fun S => S.all fun e => decide (e < i.1.length)) &&
    (decide (i.2.length = c.2.2.length) &&
      (i.2.zip c.2.2).all fun q => recOk i.1 c.2.1 q.1 q.2) &&
    decide ((c.2.2.headD ([], [])).1 = c.2.1) && linked i.1 c.2.2

private theorem all_zip_getElem {α β : Type} {g : α × β → Bool} {xs : List α} {ys : List β}
    (h : (xs.zip ys).all g = true) (hl : xs.length = ys.length) (k : ℕ) (hk : k < xs.length) :
    g (xs[k], ys[k]'(hl ▸ hk)) = true := by
  have hk' : k < (xs.zip ys).length := by simp; omega
  have := List.all_eq_true.mp h _ (List.getElem_mem hk')
  simpa [List.getElem_zip] using this

private theorem all_zip_of_getElem {α β : Type} {g : α × β → Bool} {xs : List α} {ys : List β}
    (hl : xs.length = ys.length)
    (h : ∀ k (hk : k < xs.length), g (xs[k], ys[k]'(hl ▸ hk)) = true) :
    (xs.zip ys).all g = true := by
  rw [List.all_eq_true]
  intro p hp
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
  have hkx : k < xs.length := by simp at hk; omega
  simpa [List.getElem_zip] using h k hkx

/-! ### The index list -/

private theorem rangeOk_eq {n : ℕ} {U : List ℕ} (h : rangeOk n U = true) (hn : U.length = n) :
    U = List.range n := by
  simp only [rangeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, hz⟩ := h
  have hne : U ≠ [] := by rintro rfl; simp at hl
  have hlt : ∀ i (hi : i < U.length), U[i] < (U.tail ++ [n])[i]'(hl ▸ hi) := fun i hi =>
    by simpa using all_zip_getElem (g := fun q => decide (q.1 < q.2)) hz hl i hi
  -- consecutive entries increase, and the last is below `n`
  have hstep : ∀ i (hi : i + 1 < U.length), U[i] < U[i + 1] := by
    intro i hi
    have := hlt i (by omega)
    rwa [List.getElem_append_left (by simp; omega), List.getElem_tail] at this
  have hpos : 0 < U.length := List.length_pos_of_ne_nil hne
  have hlast : U[U.length - 1]'(Nat.sub_lt hpos Nat.one_pos) < n := by
    have := hlt (U.length - 1) (by have := List.length_pos_of_ne_nil hne; omega)
    rw [List.getElem_append_right (by simp)] at this
    simpa using this
  have hgap : ∀ k i (hi : i + k < U.length), U[i]'(Nat.lt_of_le_of_lt (Nat.le_add_right i k) hi) +
      k ≤ U[i + k] := by
    intro k
    induction k with
    | zero => intro i hi; simp
    | succ k ih =>
      intro i hi
      have := ih i (by omega)
      have := hstep (i + k) (by omega)
      simp only [← Nat.add_assoc] at *
      omega
  apply List.ext_getElem (by simp [hn])
  intro i hi _
  rw [List.getElem_range]
  have h₁ := hgap i 0 (by omega)
  have h₂ := hgap (U.length - 1 - i) i (by omega)
  simp only [Nat.zero_add] at h₁
  have : i + (U.length - 1 - i) = U.length - 1 := by omega
  simp only [this] at h₂
  omega

private theorem perm_of_permOk {σ p : List ℕ} (h : permOk σ (List.range σ.length) p = true) :
    p.Perm (List.range σ.length) := by
  simp only [permOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
    at h
  obtain ⟨⟨hl, -⟩, hocc⟩ := h
  have hsub : (List.range σ.length).Subperm p :=
    (List.nodup_range).subperm fun u hu => by
      obtain ⟨e, he, rfl⟩ := hocc u hu
      exact he
  exact (hsub.perm_of_length_le (by simp [hl])).symm

/-! ### From permutation lists to permutations -/

private theorem lt_of_perm_range {N : ℕ} {p : List ℕ} (h : p.Perm (List.range N)) {e : ℕ}
    (he : e ∈ p) : e < N :=
  List.mem_range.mp (h.subset he)

private noncomputable def permOf (N : ℕ) (p : List ℕ) : Equiv.Perm (Fin N) :=
  if h : p.Perm (List.range N) then
    Equiv.ofBijective
      (fun x : Fin N => ⟨p[x.1]'(by rw [h.length_eq, List.length_range]; exact x.2),
        lt_of_perm_range h (List.getElem_mem _)⟩)
      (Finite.injective_iff_bijective.mp fun x y hxy => by
        have hn := h.nodup_iff.mpr List.nodup_range
        exact Fin.ext ((hn.getElem_inj_iff).mp (congrArg Fin.val hxy)))
  else 1

private theorem permOf_val {N : ℕ} {p : List ℕ} (h : p.Perm (List.range N)) (x : Fin N) :
    (permOf N p x : ℕ) = p[x.1]'(by rw [h.length_eq, List.length_range]; exact x.2) := by
  simp [permOf, h]

/-- Applying `ts` in order to the states `G j` steps through them. -/
private theorem foldl_states {N : ℕ} : ∀ (ts : List (Equiv.Perm (Fin N))) (G : ℕ → Fin N → Fin N),
    (∀ j (hj : j < ts.length) y, ts[j] (G j y) = G (j + 1) y) →
      ∀ y, ts.foldl (fun z s => s z) (G 0 y) = G ts.length y
  | [], _, _, _ => rfl
  | t :: ts, G, h, y => by
    rw [List.foldl_cons]
    have h0 := h 0 (by simp) y
    simp only [List.getElem_cons_zero] at h0
    rw [h0]
    exact foldl_states ts (fun j => G (j + 1))
      (fun j hj z => h (j + 1) (by simp; omega) z) y

private theorem linked_spec {σ : List ℕ} : ∀ {R : List Rec}, linked σ R = true →
    (∀ k (hk : k + 1 < R.length), R[k].2 = R[k + 1].1) ∧
      ∀ hR : R ≠ [], (R[R.length - 1]'(by have := List.length_pos_of_ne_nil hR; omega)).2 = σ
  | [], h => absurd h (by simp [linked])
  | [r], h => by
    simp only [linked, decide_eq_true_eq] at h
    exact ⟨fun k hk => by simp at hk, fun _ => by simpa using h⟩
  | r :: r' :: R, h => by
    simp only [linked, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ih₁, ih₂⟩ := linked_spec h.2
    refine ⟨fun k hk => ?_, fun _ => ?_⟩
    · cases k with
      | zero => simpa using h.1
      | succ k =>
        have := ih₁ k (by simp at hk ⊢; omega)
        simpa only [List.getElem_cons_succ] using this
    · simpa using ih₂ (List.cons_ne_nil _ _)

/-- **Soundness.** A passing certificate gives a well-formed instance and factors that fix every
element outside their subsets and whose product is `σ`. -/
private theorem check_sound {i : PermutationGenerationInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ PermutationGenerationFeasible i := by
  obtain ⟨σ, sets⟩ := i
  obtain ⟨n, U, R⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, hU⟩, hrange⟩, hσ⟩, hm⟩, hsets⟩, hlen, hrec⟩, hfirst⟩, hlink⟩ := h
  set N := σ.length with hNdef
  have hUr : U = List.range N := rangeOk_eq (hn ▸ hrange) hU
  subst hUr
  have hNpos : 0 < N := by
    simp only [rangeOk, Bool.and_eq_true, decide_eq_true_eq] at hrange
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [← hn, h0] at hrange; simp at hrange
    · exact h0
  have hσp := perm_of_permOk hσ
  refine ⟨⟨hNpos, hσp, hm, fun s hs x hx => ?_⟩, ?_⟩
  · simp only [List.all_eq_true, decide_eq_true_eq] at hsets
    exact hsets s hs x hx
  have hrecs : ∀ k (hk : k < sets.length),
      recOk σ (List.range N) sets[k] (R[k]'(hlen ▸ hk)) = true :=
    fun k hk => all_zip_getElem (g := fun q => recOk σ (List.range N) q.1 q.2) hrec hlen k hk
  obtain ⟨hchain, hlast⟩ := linked_spec hlink
  -- The states: the index list, then the second list of each record.
  let π : ℕ → List ℕ := fun k => if k = 0 then List.range N else (R.getD (k - 1) ([], [])).2
  have hπ0 : π 0 = List.range N := rfl
  have hπs : ∀ k (hk : k < R.length), π (k + 1) = R[k].2 := by
    intro k hk; simp [π, hk]
  have hb : ∀ k (hk : k < R.length), R[k].1 = π k := by
    intro k hk
    cases k with
    | zero =>
      have hR : R ≠ [] := List.ne_nil_of_length_pos hk
      obtain ⟨r, R', rfl⟩ := List.exists_cons_of_ne_nil hR
      simpa [hπ0] using hfirst
    | succ k => rw [← hchain k hk, hπs k (by omega)]
  have hperm : ∀ k, k ≤ R.length → (π k).Perm (List.range N) := by
    intro k hk
    cases k with
    | zero => exact List.Perm.refl _
    | succ k =>
      rw [hπs k (by omega)]
      have := hrecs k (by omega)
      simp only [recOk, Bool.and_eq_true] at this
      exact perm_of_permOk this.1
  have hstep : ∀ k (hk : k < R.length), stepOk sets[k] (π k) (π (k + 1)) = true := by
    intro k hk
    have := hrecs k (by omega)
    simp only [recOk, Bool.and_eq_true] at this
    rw [← hb k hk, hπs k hk]
    exact this.2
  have hπm : π R.length = σ := by
    have hR : R ≠ [] := List.ne_nil_of_length_pos (by omega)
    have := hπs (R.length - 1) (by have := List.length_pos_of_ne_nil hR; omega)
    rw [Nat.sub_add_cancel (List.length_pos_of_ne_nil hR)] at this
    rw [this, hlast hR]
  -- The factors.
  let τ : Fin sets.length → Equiv.Perm (Fin N) := fun k =>
    (permOf N (π k)).symm.trans (permOf N (π (k + 1)))
  refine ⟨τ, fun k x hx => ?_, fun x => ?_⟩
  · -- `τ k` fixes every element outside its subset.
    set y := (permOf N (π k)).symm x with hy
    have hxy : permOf N (π k) y = x := by simp [hy]
    have hk : k.1 < R.length := hlen ▸ k.2
    have hs := hstep k.1 hk
    simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at hs
    have hpt := all_zip_getElem (g := fun q => sets[k.1].any (fun s => decide (s = q.1)) ||
      decide (q.2 = q.1)) hs.2 hs.1 y.1 (by rw [(hperm k.1 hk.le).length_eq]; simp)
    have hval : (π k.1)[y.1]'(by rw [(hperm k.1 hk.le).length_eq]; simp) = x := by
      rw [← permOf_val (hperm k.1 hk.le), hxy]
    simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hpt
    rcases hpt with ⟨s, hsS, hs'⟩ | heq
    · exact absurd (by rw [← hval, ← hs']; exact hsS) hx
    · apply Fin.ext
      change (permOf N (π (k.1 + 1)) y : ℕ) = x
      rw [permOf_val (hperm (k.1 + 1) hk), heq, hval]
  · -- The product is `σ`.
    have hfold := foldl_states (List.ofFn τ) (fun j => ⇑(permOf N (π j)))
      (fun j hj z => by
        simp only [List.getElem_ofFn, τ, Equiv.trans_apply, Equiv.symm_apply_apply]) x
    have h0 : permOf N (π 0) x = x := by
      apply Fin.ext; rw [permOf_val (hperm 0 (Nat.zero_le _))]; simp [hπ0]
    rw [h0, List.length_ofFn] at hfold
    have hlen' : sets.length = R.length := hlen
    rw [hfold, permOf_val (hperm _ (hlen ▸ le_refl _))]
    simp only [hlen', hπm]
    exact (List.getD_eq_getElem _ _ _).symm

/-! ### Completeness -/

private theorem foldl_perm {N : ℕ} : ∀ (ts : List (Equiv.Perm (Fin N))),
    ∃ e : Equiv.Perm (Fin N), ∀ x, ts.foldl (fun y s => s y) x = e x
  | [] => ⟨1, fun _ => rfl⟩
  | t :: ts => by
    obtain ⟨e, he⟩ := foldl_perm ts
    exact ⟨t.trans e, fun x => by simp [he]⟩

/-- The state after the first `j` factors. -/
private def stateAt {N m : ℕ} (τ : Fin m → Equiv.Perm (Fin N)) (j : ℕ) (x : Fin N) : Fin N :=
  ((List.ofFn τ).take j).foldl (fun y s => s y) x

private def stateList {N m : ℕ} (τ : Fin m → Equiv.Perm (Fin N)) (j : ℕ) : List ℕ :=
  List.ofFn fun x : Fin N => (stateAt τ j x : ℕ)

private theorem stateAt_succ {N m : ℕ} (τ : Fin m → Equiv.Perm (Fin N)) (k : Fin m) (x : Fin N) :
    stateAt τ (k.1 + 1) x = τ k (stateAt τ k.1 x) := by
  simp only [stateAt]
  rw [List.take_add_one, List.foldl_append]
  simp

private theorem ofFn_val_eq_range (N : ℕ) : (List.ofFn fun x : Fin N => (x : ℕ)) = List.range N :=
  List.ext_getElem (by simp) fun i _ _ => by simp

private theorem stateList_zero {N m : ℕ} (τ : Fin m → Equiv.Perm (Fin N)) :
    stateList τ 0 = List.range N := by
  simp only [stateList, stateAt, List.take_zero, List.foldl_nil]
  exact ofFn_val_eq_range N

private theorem permOk_stateList {N m : ℕ} {σ : List ℕ} (hN : σ.length = N)
    (τ : Fin m → Equiv.Perm (Fin N)) (j : ℕ) :
    permOk σ (List.range σ.length) (stateList τ j) = true := by
  simp only [permOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    stateList, List.length_ofFn, List.mem_ofFn, List.mem_range, hN]
  obtain ⟨e, he⟩ := foldl_perm ((List.ofFn τ).take j)
  refine ⟨⟨trivial, fun a ⟨x, hx⟩ => hx ▸ (stateAt τ j x).2⟩, fun u hu => ?_⟩
  refine ⟨u, ⟨e.symm ⟨u, hu⟩, ?_⟩, rfl⟩
  simp [stateAt, he]

private def certificateOf {N m : ℕ} (τ : Fin m → Equiv.Perm (Fin N)) : Certificate :=
  (N, List.range N, List.ofFn fun k : Fin m => (stateList τ k.1, stateList τ (k.1 + 1)))

private theorem linked_of_getElem {σ : List ℕ} : ∀ {R : List Rec}, R ≠ [] →
    (∀ k (hk : k + 1 < R.length), R[k].2 = R[k + 1].1) →
      (∀ hR : R ≠ [], (R[R.length - 1]'(by have := List.length_pos_of_ne_nil hR; omega)).2 = σ) →
        linked σ R = true
  | [], hne, _, _ => absurd rfl hne
  | [r], _, _, h => by simpa [linked] using h (List.cons_ne_nil _ _)
  | r :: r' :: R, _, h₁, h₂ => by
    simp only [linked, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by simpa using h₁ 0 (by simp),
      linked_of_getElem (List.cons_ne_nil _ _) (fun k hk => ?_) fun _ => ?_⟩
    · have := h₁ (k + 1) (by simp at hk ⊢; omega)
      simpa only [List.getElem_cons_succ] using this
    · simpa using h₂ (List.cons_ne_nil _ _)

private theorem rangeOk_range {N : ℕ} (hN : 0 < N) : rangeOk N (List.range N) = true := by
  have hl : (List.range N).length = ((List.range N).tail ++ [N]).length := by simp; omega
  simp only [rangeOk, hl, decide_true, Bool.true_and]
  refine all_zip_of_getElem hl fun i hi => ?_
  simp only [List.getElem_range, decide_eq_true_eq]
  by_cases h : i < N - 1
  · rw [List.getElem_append_left (by simp; omega), List.getElem_tail, List.getElem_range]
    omega
  · rw [List.getElem_append_right (by simp; omega)]
    simp at hi ⊢
    omega

/-- **Completeness.** A well-formed instance with factors that fix every element outside their
subsets and whose product is `σ` passes the certificate of the factors. -/
private theorem check_complete {i : PermutationGenerationInstance} (hw : WellFormed i)
    (τ : Fin i.2.length → Equiv.Perm (Fin i.1.length))
    (hfix : ∀ k (x : Fin i.1.length), (x : ℕ) ∉ i.2.get k → τ k x = x)
    (hprod : ∀ x : Fin i.1.length,
      (((List.ofFn τ).foldl (fun (y : Fin i.1.length) s => s y) x : Fin i.1.length) : ℕ) =
        i.1.getD x 0) :
    check i (certificateOf τ) = true := by
  obtain ⟨σ, sets⟩ := i
  obtain ⟨hNpos, hσp, hm, hsets⟩ := hw
  dsimp only at τ hfix hprod hNpos hσp hm hsets ⊢
  simp only [check, certificateOf, Bool.and_eq_true, decide_eq_true_eq, List.length_range,
    List.length_ofFn]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨trivial, trivial⟩, rangeOk_range hNpos⟩, ?_⟩, hm⟩, ?_⟩, trivial, ?_⟩, ?_⟩, ?_⟩
  · -- `σ` is a permutation of the indices
    simp only [permOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
    exact ⟨⟨trivial, fun e he => lt_of_perm_range hσp he⟩,
      fun u hu => ⟨u, hσp.symm.subset hu, rfl⟩⟩
  · simp only [List.all_eq_true, decide_eq_true_eq]
    exact hsets
  · -- the records
    refine all_zip_of_getElem (by simp) fun k hk => ?_
    simp only [List.getElem_ofFn, recOk, Bool.and_eq_true]
    refine ⟨permOk_stateList rfl τ (k + 1), ?_⟩
    simp only [stepOk, stateList, List.length_ofFn, decide_true, Bool.true_and]
    refine all_zip_of_getElem (by simp) fun x hx => ?_
    simp only [List.getElem_ofFn, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
    have hs := stateAt_succ τ ⟨k, hk⟩ ⟨x, by simpa using hx⟩
    by_cases hmem : (stateAt τ k ⟨x, by simpa using hx⟩ : ℕ) ∈ sets[k]
    · exact Or.inl ⟨_, hmem, rfl⟩
    · refine Or.inr ?_
      rw [hs, hfix ⟨k, hk⟩ _ (by simpa using hmem)]
  · -- the first record starts at the identity
    have hhead : ∀ (l : List Rec) (h : 0 < l.length) d, l.headD d = l[0] := by
      intro l h d
      cases l with
      | nil => simp at h
      | cons => rfl
    refine decide_eq_true ?_
    rw [hhead _ (by simpa using hm)]
    simp [List.getElem_ofFn, stateList_zero]
  · -- the records chain up to `σ`
    have htake : (List.ofFn τ).take sets.length = List.ofFn τ := List.take_of_length_le (by simp)
    have hfull : stateList τ sets.length = σ := by
      apply List.ext_getElem (by simp [stateList])
      intro x hx _
      simp only [stateList, List.getElem_ofFn, stateAt, htake]
      rw [hprod ⟨x, by simpa [stateList] using hx⟩, List.getD_eq_getElem]
    refine linked_of_getElem (List.ne_nil_of_length_pos (by simpa using hm))
      (fun k hk => by simp [List.getElem_ofFn]) fun hR => ?_
    have hpos : 0 < sets.length := hm
    simp only [List.getElem_ofFn, List.length_ofFn]
    rw [Nat.sub_add_cancel hpos, hfull]


/-! ### The check on raw bit strings -/

/-- Two binary naturals are equal, read on the triple `delimit c ++ delimit x ++ y`. -/
private def natEq3 (_c x y : List Bool) : Bool := decide (decodeNat x = decodeNat y)

/-- The check that always passes, so that `all2` only compares lengths. -/
private def trueP3 (_c _x _y : List Bool) : Bool := true

/-- Two raw lists of binary naturals are equal. -/
private def listEqRaw (xs ys : List Bool) : Bool := all2 natEq3 [] xs ys

/-- Two raw lists have the same number of frames. -/
private def lenEqRaw (xs ys : List Bool) : Bool := all2 trueP3 [] xs ys

/-- Two binary naturals are equal, read on `delimit u ++ v`. -/
private def natEqRaw (u v : List Bool) : Bool := decide (decodeNat v = decodeNat u)

/-- An entry `e` is below the length of the image list `s`, read on `delimit s ++ e`. -/
private def ltLenRaw (s e : List Bool) : Bool := frameLt e s

/-- The natural `u` occurs in the list `p`, read on `delimit p ++ u`. -/
private def occursRaw (p u : List Bool) : Bool := anyF natEqRaw u p

/-- `permOk`, read on the context `c = delimit s ++ U` and the list `p`. -/
private def permRaw (c p : List Bool) : Bool :=
  lenEqRaw p (firstFrame c) && allF ltLenRaw (firstFrame c) p && allF occursRaw p (afterFrame c)

/-- One position of `stepOk`, read on `delimit S ++ delimit x ++ y`. -/
private def stepPtRaw (S x y : List Bool) : Bool :=
  anyF natEqRaw x S || decide (decodeNat y = decodeNat x)

/-- `recOk`, read on the context `c = delimit s ++ U`, a subset `S` and a record `r`. -/
private def recOkRaw (c S r : List Bool) : Bool :=
  permRaw c (afterFrame r) && all2 stepPtRaw S (firstFrame r) (afterFrame r)

/-- A record `r` and the next record `r'`, or the end marker `[]`, read on the image list `s`. -/
private def linkRaw (s r r' : List Bool) : Bool :=
  if r'.isEmpty then listEqRaw (afterFrame r) s else listEqRaw (afterFrame r) (firstFrame r')

/-- `a < b` for binary naturals, read on the triple `delimit c ++ delimit a ++ b`. -/
private def ltRaw3 (_c a b : List Bool) : Bool := decide (decodeNat a < decodeNat b)

/-- Every element of a subset `S` is below the length of the image list `s`. -/
private def setOkRaw (s S : List Bool) : Bool := allF ltLenRaw s S

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  frameCountEq (firstFrame w) (firstFrame x) &&
    lenEqRaw (firstFrame (afterFrame w)) (firstFrame x) &&
    all2 ltRaw3 [] (firstFrame (afterFrame w))
      (afterFrame (firstFrame (afterFrame w)) ++ delimit (firstFrame w)) &&
    permRaw (delimit (firstFrame x) ++ firstFrame (afterFrame w)) (firstFrame x) &&
    frameLt [] (afterFrame x) &&
    allF setOkRaw (firstFrame x) (afterFrame x) &&
    all2 recOkRaw (delimit (firstFrame x) ++ firstFrame (afterFrame w)) (afterFrame x)
      (afterFrame (afterFrame w)) &&
    listEqRaw (firstFrame (firstFrame (afterFrame (afterFrame w)))) (firstFrame (afterFrame w)) &&
    all2 linkRaw (firstFrame x) (afterFrame (afterFrame w))
      (afterFrame (afterFrame (afterFrame w)) ++ delimit [])

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := PermutationGenerationInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem blocks_of_decode' {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs, x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem map_decodeNat {bs : List (List Bool)} {as : List ℕ}
    (h : List.Forall₂ (fun b a => bitDecode (α := ℕ) b = some a) bs as) :
    bs.map decodeNat = as := by
  induction h with
  | nil => rfl
  | cons hba _ ih => simp [decodeNat_eq_of_decode hba, ih]

private theorem zip_all_eq (as bs : List ℕ) :
    (decide (as.length = bs.length) && (as.zip bs).all fun q => decide (q.1 = q.2)) =
      decide (as = bs) := by
  induction as generalizing bs with
  | nil => cases bs <;> simp
  | cons a as ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      have := ih bs
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons, List.all_cons,
        List.cons.injEq] at this ⊢
      cases h : decide (a = b) <;> simp_all

private theorem listEqRaw_eq {xs ys : List Bool} {as bs : List ℕ}
    (hx : bitDecode xs = some as) (hy : bitDecode ys = some bs) :
    listEqRaw xs ys = decide (as = bs) := by
  rw [listEqRaw, all2_decode hx hy (fun x y a b ha hb => by
    rw [natEq3, decodeNat_eq_of_decode ha, decodeNat_eq_of_decode hb]), zip_all_eq]

private theorem lenEqRaw_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {xs ys : List Bool} {as : List α} {bs : List β}
    (hx : bitDecode xs = some as) (hy : bitDecode ys = some bs) :
    lenEqRaw xs ys = decide (as.length = bs.length) := by
  rw [lenEqRaw, all2_decode hx hy (Q := fun _ _ => true) (fun _ _ _ _ _ _ => rfl)]
  simp

private theorem permRaw_eq {sR UR pR : List Bool} {σ U p : List ℕ} (hs : bitDecode sR = some σ)
    (hU : bitDecode UR = some U) (hp : bitDecode pR = some p) :
    permRaw (delimit sR ++ UR) pR = permOk σ U p := by
  simp only [permRaw, permOk, firstFrame_delimit, afterFrame_delimit, lenEqRaw_eq hp hs]
  rw [allF_decode hp (Q := fun e => decide (e < σ.length)) (fun e a he => by
      rw [ltLenRaw, frameLt_decode hs, decodeNat_eq_of_decode he]),
    allF_decode hU (Q := fun u => p.any fun e => decide (e = u)) (fun u a hu => by
      rw [occursRaw, anyF_decode hp (fun e b he => by
        rw [natEqRaw, decodeNat_eq_of_decode he, decodeNat_eq_of_decode hu])])]

private theorem recOkRaw_eq {sR UR SR rR : List Bool} {σ U S : List ℕ} {r : Rec}
    (hs : bitDecode sR = some σ) (hU : bitDecode UR = some U) (hS : bitDecode SR = some S)
    (hr : bitDecode rR = some r) :
    recOkRaw (delimit sR ++ UR) SR rR = recOk σ U S r := by
  obtain ⟨b, a⟩ := r
  obtain ⟨hb, ha⟩ := decode_pair_fields hr
  simp only [recOkRaw, recOk, permRaw_eq hs hU ha, stepOk]
  rw [all2_decode hb ha (fun x y u v hu hv => by
    rw [stepPtRaw, decodeNat_eq_of_decode hu, decodeNat_eq_of_decode hv,
      anyF_decode hS (fun e c he => by rw [natEqRaw, decodeNat_eq_of_decode he,
        decodeNat_eq_of_decode hu])])]

private theorem setOkRaw_eq {sR SR : List Bool} {σ S : List ℕ} (hs : bitDecode sR = some σ)
    (hS : bitDecode SR = some S) :
    setOkRaw sR SR = S.all fun e => decide (e < σ.length) := by
  rw [setOkRaw, allF_decode hS (fun e a he => by
    rw [ltLenRaw, frameLt_decode hs, decodeNat_eq_of_decode he])]

private theorem rangeRaw_eq {NR UR : List Bool} {n : ℕ} {U : List ℕ}
    (hN : bitDecode NR = some n) (hU : bitDecode UR = some U) :
    all2 ltRaw3 [] UR (afterFrame UR ++ delimit NR) = rangeOk n U := by
  obtain ⟨bs, rfl, hf⟩ := blocks_of_decode' hU
  have hmap := map_decodeNat hf
  have hafter : afterFrame (bs.map delimit).flatten = (bs.tail.map delimit).flatten := by
    cases bs <;> simp
  have hys : (bs.tail.map delimit).flatten ++ delimit NR =
      ((bs.tail ++ [NR]).map delimit).flatten := by simp
  rw [hafter, hys, all2_frames, rangeOk, ← hmap]
  simp only [List.length_append, List.length_tail, List.length_singleton, List.length_map]
  congr 1
  have hz : ((bs.map decodeNat).zip ((bs.map decodeNat).tail ++ [n])) =
      (bs.zip (bs.tail ++ [NR])).map fun p => (decodeNat p.1, decodeNat p.2) := by
    have hn : [n] = [NR].map decodeNat := by simp [decodeNat_eq_of_decode hN]
    rw [hn, ← List.map_tail, ← List.map_append, List.zip_map]
    rfl
  rw [hz, List.all_map]
  rfl

private theorem isEmpty_of_decode_rec {b : List Bool} {r : Rec}
    (h : bitDecode (α := Rec) b = some r) : b.isEmpty = false := by
  obtain ⟨p, q, rfl, -, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  cases hp : delimit p ++ q with
  | nil =>
    have := congrArg List.length hp
    simp [length_delimit] at this
  | cons _ _ => rfl

private theorem link_zip {sR : List Bool} {σ : List ℕ} (hs : bitDecode sR = some σ)
    {bs : List (List Bool)} {R : List Rec}
    (hf : List.Forall₂ (fun b r => bitDecode (α := Rec) b = some r) bs R) (hne : bs ≠ []) :
    ((bs.zip (bs.tail ++ [[]])).all fun p => linkRaw sR p.1 p.2) = linked σ R := by
  induction hf with
  | nil => exact absurd rfl hne
  | @cons b r bs R hbr hrest ih =>
    obtain ⟨-, ha⟩ := decode_pair_fields (b := r.2) (a := r.1) hbr
    cases hrest with
    | nil =>
      simp [linkRaw, linked, listEqRaw_eq ha hs]
    | @cons b' r' bs' R' hbr' hrest' =>
      obtain ⟨hb', -⟩ := decode_pair_fields (b := r'.2) (a := r'.1) hbr'
      have hz : (b :: b' :: bs').zip ((b :: b' :: bs').tail ++ [[]]) =
          (b, b') :: (b' :: bs').zip ((b' :: bs').tail ++ [[]]) := by simp
      rw [hz, List.all_cons, ih (List.cons_ne_nil _ _)]
      simp only [linkRaw, isEmpty_of_decode_rec hbr', Bool.false_eq_true, ite_false,
        listEqRaw_eq ha hb', linked]

private theorem linkRaw_eq {sR RR : List Bool} {σ : List ℕ} {R : List Rec}
    (hs : bitDecode sR = some σ) (hR : bitDecode RR = some R) :
    all2 linkRaw sR RR (afterFrame RR ++ delimit []) = linked σ R := by
  obtain ⟨bs, rfl, hf⟩ := blocks_of_decode' hR
  have hafter : afterFrame (bs.map delimit).flatten = (bs.tail.map delimit).flatten := by
    cases bs <;> simp
  have hys : (bs.tail.map delimit).flatten ++ delimit [] =
      ((bs.tail ++ [[]]).map delimit).flatten := by simp
  rw [hafter, hys, all2_frames]
  cases hf with
  | nil => simp [linked]
  | @cons b r bs' R' hbr hrest =>
    have hlen : decide ((b :: bs').length = ((b :: bs').tail ++ [[]]).length) = true := by simp
    rw [hlen, Bool.true_and]
    exact link_zip hs (.cons hbr hrest) (List.cons_ne_nil _ _)

private theorem firstRaw_eq {UR RR : List Bool} {U : List ℕ} {R : List Rec}
    (hU : bitDecode UR = some U) (hR : bitDecode RR = some R) :
    listEqRaw (firstFrame (firstFrame RR)) UR = decide ((R.headD ([], [])).1 = U) := by
  obtain ⟨bs, rfl, hf⟩ := blocks_of_decode' hR
  cases hf with
  | nil =>
    have h0 : bitDecode (α := List ℕ) [] = some [] := rfl
    simp only [List.map_nil, List.flatten_nil, firstFrame_nil, List.headD_nil]
    exact listEqRaw_eq h0 hU
  | @cons b r bs R hbr _ =>
    obtain ⟨hb, -⟩ := decode_pair_fields (b := r.2) (a := r.1) hbr
    simp only [List.map_cons, List.flatten_cons, firstFrame_delimit, List.headD_cons]
    exact listEqRaw_eq hb hU

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : PermutationGenerationInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨σ, sets⟩ := i
  obtain ⟨n, U, R⟩ := c
  obtain ⟨hs, hS⟩ := decode_pair_fields hx
  obtain ⟨hN, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hU, hR⟩ := decode_pair_fields hw₁
  simp only [checkRaw, check]
  rw [frameCountEq_decode hs, decodeNat_eq_of_decode hN, lenEqRaw_eq hU hs, rangeRaw_eq hN hU,
    permRaw_eq hs hU hs, frameLt_decode hS, allF_decode hS (fun S T hT => setOkRaw_eq hs hT),
    all2_decode hS hR (fun S r T rr hT hr => recOkRaw_eq hs hU hT hr), firstRaw_eq hU hR,
    linkRaw_eq hs hR]
  rfl

private theorem verify_of_decode {x w : List Bool} {i : PermutationGenerationInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := PermutationGenerationInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyTrue : IsPolyTime fun _ : List Bool => true := by
  have h := polyHead (polyConst [true])
  convert h using 2
  rfl

private theorem polyListEq {X Y : List Bool → List Bool} (hX : IsPolyTime X) (hY : IsPolyTime Y) :
    IsPolyTime fun s => listEqRaw (X s) (Y s) :=
  polyAll2 (P := natEq3) (polyNatEq (polyAfterFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyAfterFrame)) (polyConst []) hX hY

private theorem polyLenEq {X Y : List Bool → List Bool} (hX : IsPolyTime X) (hY : IsPolyTime Y) :
    IsPolyTime fun s => lenEqRaw (X s) (Y s) :=
  polyAll2 (P := trueP3) polyTrue (polyConst []) hX hY

private theorem polyNatEqRaw : IsPolyTime fun s => natEqRaw (firstFrame s) (afterFrame s) :=
  polyNatEq polyAfterFrame polyFirstFrame

private theorem polyLtLen : IsPolyTime fun s => ltLenRaw (firstFrame s) (afterFrame s) :=
  polyFrameLt polyAfterFrame polyFirstFrame

private theorem polyPermRaw {C P : List Bool → List Bool} (hC : IsPolyTime C) (hP : IsPolyTime P) :
    IsPolyTime fun s => permRaw (C s) (P s) := by
  have hOcc : IsPolyTime fun s => occursRaw (firstFrame s) (afterFrame s) :=
    polyAnyF polyNatEqRaw polyAfterFrame polyFirstFrame
  exact combine Bool.and (combine Bool.and (polyLenEq hP (hC.comp polyFirstFrame))
    (polyAllF polyLtLen (hC.comp polyFirstFrame) hP))
    (polyAllF hOcc hP (hC.comp polyAfterFrame))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- On a triple `delimit c ++ delimit x ++ y`: the context, the middle frame and the rest.
  have hc := hF
  have hx := hA.comp hF
  have hy := hA.comp hA
  have hStep : IsPolyTime fun s => stepPtRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyAnyF polyNatEqRaw hx hc) (polyNatEq hy hx)
  have hRec : IsPolyTime fun s => recOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyPermRaw hc (hy.comp hA))
      (polyAll2 hStep hx (hy.comp hF) (hy.comp hA))
  have hLink : IsPolyTime fun s => linkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyIteB (hy.comp polyIsEmpty) (polyListEq (hx.comp hA) hc)
      (polyListEq (hx.comp hA) (hy.comp hF))
  have hLt : IsPolyTime fun s => ltRaw3 (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyNatLt hx hy
  have hSet : IsPolyTime fun s => setOkRaw (firstFrame s) (afterFrame s) :=
    polyAllF polyLtLen hF hA
  have hs := hX.comp hF
  have hS := hX.comp hA
  have hN := hW.comp hF
  have hU := (hW.comp hA).comp hF
  have hR := (hW.comp hA).comp hA
  have hctx := polyPack hs hU
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyFrameCountEq hN hs) (polyLenEq hU hs))
      (polyAll2 hLt (polyConst []) hU (polyAppend (hU.comp hA)
        (hN.comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit))))
      (polyPermRaw hctx hs)) (polyFrameLt (polyConst []) hS)) (polyAllF hSet hs hS))
      (polyAll2 hRec hctx hS hR)) (polyListEq ((hR.comp hF).comp hF) hU))
    (polyAll2 hLink hs hR (polyAppend (hR.comp hA) (polyConst (delimit []))))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable PermutationGenerationInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_list polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list polyDecodable_nat) (polyDecodable_list (polyDecodable_prod
        (polyDecodable_list polyDecodable_nat) (polyDecodable_list polyDecodable_nat))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_encode_index_list_le (N : ℕ) (p : List ℕ) (hl : p.length = N)
    (h : ∀ e ∈ p, e < N) : (bitEncode p).length ≤ N * (2 * N + 1) := by
  have hs : N.size ≤ N := Nat.size_le.mpr Nat.lt_two_pow_self
  have := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le p N.size
    (fun e he => Nat.size_le_size (h e he).le)
  rw [hl] at this
  exact this.trans (Nat.mul_le_mul_left _ (by omega))

private theorem length_encode_recs_le (R : List Rec) (B : ℕ)
    (h : ∀ r ∈ R, (bitEncode r).length ≤ B) : (bitEncode R).length ≤ R.length * (2 * B + 1) := by
  induction R with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons r R ih =>
    have hr := h r (by simp)
    have hR := ih fun q hq => h q (by simp [hq])
    change (delimit (bitEncode r) ++ bitEncode R).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem stateList_spec {N m : ℕ} (τ : Fin m → Equiv.Perm (Fin N)) (j : ℕ) :
    (stateList τ j).length = N ∧ ∀ e ∈ stateList τ j, e < N := by
  refine ⟨by simp [stateList], fun e he => ?_⟩
  simp only [stateList, List.mem_ofFn] at he
  obtain ⟨x, rfl⟩ := he
  exact (stateAt τ j x).2

/-- **The certificate is short.** On an encoding `x` of an instance, the certificate of factors
`τ` is at most `16 (|x| + 1)³` bits long. -/
private theorem length_certificateOf_le {x : List Bool} {i : PermutationGenerationInstance}
    (hx : bitDecode x = some i) (τ : Fin i.2.length → Equiv.Perm (Fin i.1.length)) :
    (bitEncode (certificateOf τ)).length ≤ 16 * (x.length + 1) ^ 3 := by
  obtain ⟨σ, sets⟩ := i
  have hN : σ.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hx
  have hm : sets.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le hx
  dsimp only at τ ⊢
  have hL : ∀ j, (bitEncode (stateList τ j)).length ≤ σ.length * (2 * σ.length + 1) := fun j =>
    length_encode_index_list_le σ.length _ (stateList_spec τ j).1 (stateList_spec τ j).2
  have hU : (bitEncode (List.range σ.length)).length ≤ σ.length * (2 * σ.length + 1) :=
    length_encode_index_list_le σ.length _ (List.length_range) fun e he => List.mem_range.mp he
  have hrec : ∀ r ∈ (List.ofFn fun k : Fin sets.length =>
      (stateList τ k.1, stateList τ (k.1 + 1))),
      (bitEncode r).length ≤ 3 * (σ.length * (2 * σ.length + 1)) + 1 := by
    intro r hr
    simp only [List.mem_ofFn] at hr
    obtain ⟨k, rfl⟩ := hr
    change (delimit (bitEncode (stateList τ k.1)) ++ bitEncode (stateList τ (k.1 + 1))).length ≤ _
    simp only [List.length_append, length_delimit]
    have := hL k.1
    have := hL (k.1 + 1)
    omega
  have hR := length_encode_recs_le _ _ hrec
  rw [List.length_ofFn] at hR
  have hNs : σ.length.size ≤ σ.length := Nat.size_le.mpr Nat.lt_two_pow_self
  change (delimit (bitEncode σ.length) ++ (delimit (bitEncode (List.range σ.length)) ++
    bitEncode (List.ofFn fun k : Fin sets.length =>
      (stateList τ k.1, stateList τ (k.1 + 1))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have hNX : σ.length * (2 * σ.length + 1) ≤ x.length * (2 * x.length + 1) :=
    Nat.mul_le_mul hN (by omega)
  have hmX : sets.length * (2 * (3 * (σ.length * (2 * σ.length + 1)) + 1) + 1) ≤
      x.length * (2 * (3 * (x.length * (2 * x.length + 1)) + 1) + 1) :=
    Nat.mul_le_mul hm (by omega)
  nlinarith

/-- **PERMUTATION GENERATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem permutationGeneration_mem_NP :
    permutationGenerationDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PermutationGenerationInstance) x with
  | none =>
    simp [permutationGenerationDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [permutationGenerationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, τ, hfix, hprod⟩
      refine ⟨bitEncode (certificateOf τ), ?_, ?_⟩
      · simpa using length_certificateOf_le hx τ
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw τ hfix hprod
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.PermutationGeneration
