/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnsignedTranslocationDistanceDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Tactic.Linarith

/-!
# UNSIGNED TRANSLOCATION DISTANCE belongs to NP

A feasible well-formed instance `(A, B, K)` over `n` genes admits a translocation sequence from
`A` to a genome identical to `B` of length `t ≤ min K (7 * n)`: if `A` can reach `B` in some
number of translocations, then `A` and `B` have the same singleton chromosomes and the same set of
endpoints on chromosomes of length at least `2`, and a three-phase constructive bound (derived
here) transforms `A` into a genome identical to `B` in at most `7 * n` steps (pairing endpoints in
at most `n` steps, moving internal genes to their target chromosomes in at most `2 * n` steps, and
sorting each chromosome's internal genes in at most `4 * n` steps).

A certificate gives the final genome `Gₜ` and the list of transitions `(Gₛ, swₛ)` for `s < t`,
where each `swₛ` records the three surrounding chromosome lists, the four nonempty segments, the
translocation type (prefix-prefix or prefix-suffix), and the index order. The verifier checks
decodability, well-formedness, `t ≤ K`, `G₀ = A`, `GenomeIdentical Gₜ B`, and every transition
step. We prove that this check on decoded values is `PolyRaw`; `mem_NP_of_polyRaw` handles
decoding and canonicalization of both the instance and the certificate.

`mem_NP_of_polyRaw` replaces the explicit verifier, whose normalization scans and list decoding
lemmas came from `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`, whose bound on decoded
naturals came from `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, and whose
nonempty-frame lemma came from `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnsignedTranslocationDistance

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### List and split helpers -/

private abbrev Genome := List (List ℕ)

private abbrev StepWitness :=
  (Genome × Genome × Genome) × (List ℕ × List ℕ) × (List ℕ × List ℕ) × (Bool × Bool)

private abbrev Certificate := Genome × List (Genome × StepWitness)

private theorem split_at_one {α : Type} (L : List α) {k : ℕ} (hk : k < L.length) (w : α) :
    ∃ P Q : List α, L = P ++ [L[k]] ++ Q ∧ L.set k w = P ++ [w] ++ Q := by
  refine ⟨L.take k, L.drop (k + 1), ?_, ?_⟩
  · rw [List.take_append_getElem hk, List.take_append_drop]
  · simp [List.set_eq_take_append_cons_drop, hk]

private theorem split_at_two {α : Type} (L : List α) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (hij : i < j) (u v : α) :
    ∃ L₁ L₂ L₃ : List α,
      L = L₁ ++ [L[i]] ++ L₂ ++ [L[j]] ++ L₃ ∧
      (L.set i u).set j v = L₁ ++ [u] ++ L₂ ++ [v] ++ L₃ := by
  induction L generalizing i j with
  | nil => simp at hi
  | cons a L ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        obtain ⟨L₂, L₃, hL, hs⟩ := split_at_one L (by simpa using hj) v
        refine ⟨[], L₂, L₃, ?_, ?_⟩
        · simpa [List.append_assoc] using congrArg (a :: ·) hL
        · simpa [List.append_assoc] using congrArg (u :: ·) hs
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        obtain ⟨L₁, L₂, L₃, hL, hs⟩ := ih (by simpa using hi) (by simpa using hj) (by omega)
        refine ⟨a :: L₁, L₂, L₃, ?_, ?_⟩
        · simpa [List.append_assoc] using congrArg (a :: ·) hL
        · simpa [List.append_assoc] using congrArg (a :: ·) hs

private theorem set_set_split {α : Type} (L₁ L₂ L₃ : List α) (a b u v : α) :
    let L := L₁ ++ [a] ++ L₂ ++ [b] ++ L₃
    (L.set L₁.length u).set (L₁.length + 1 + L₂.length) v =
      L₁ ++ [u] ++ L₂ ++ [v] ++ L₃ := by
  have h1 : L₁ ++ [a] ++ L₂ ++ [b] ++ L₃ = L₁ ++ a :: (L₂ ++ b :: L₃) := by
    simp [List.append_assoc]
  have h2 : L₁ ++ u :: (L₂ ++ b :: L₃) = (L₁ ++ [u] ++ L₂) ++ b :: L₃ := by
    simp [List.append_assoc]
  have h3 : (L₁ ++ [u] ++ L₂).length = L₁.length + 1 + L₂.length := by simp; omega
  dsimp only
  rw [h1, List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero, h2, ← h3,
    List.set_append_right _ _ le_rfl, Nat.sub_self, List.set_cons_zero]
  simp [List.append_assoc]

private theorem getElem_split_fst {α : Type} (L₁ L₂ L₃ : List α) (a b : α) :
    (L₁ ++ [a] ++ L₂ ++ [b] ++ L₃)[L₁.length]'(by simp) = a := by
  have h1 : L₁ ++ [a] ++ L₂ ++ [b] ++ L₃ = L₁ ++ a :: (L₂ ++ b :: L₃) := by
    simp [List.append_assoc]
  simp only [h1]
  rw [List.getElem_append_right le_rfl]
  simp

private theorem getElem_split_snd {α : Type} (L₁ L₂ L₃ : List α) (a b : α) :
    (L₁ ++ [a] ++ L₂ ++ [b] ++ L₃)[L₁.length + 1 + L₂.length]'(by simp; omega) = b := by
  have h1 : L₁ ++ [a] ++ L₂ ++ [b] ++ L₃ = (L₁ ++ [a] ++ L₂) ++ b :: L₃ := by
    simp [List.append_assoc]
  have h2 : (L₁ ++ [a] ++ L₂).length = L₁.length + 1 + L₂.length := by simp; omega
  simp only [h1, ← h2]
  rw [List.getElem_append_right le_rfl]
  simp

private theorem filter_length_lt {α : Type} {l : List α} {f g : α → Bool}
    (himp : ∀ x ∈ l, f x = true → g x = true) (hex : ∃ x ∈ l, g x = true ∧ f x = false) :
    (l.filter f).length < (l.filter g).length := by
  have heq : (l.filter g).countP f = l.countP f := by
    rw [List.countP_filter]
    exact List.countP_congr fun x hx => by simpa using himp x hx
  obtain ⟨x, hx, hg, hf⟩ := hex
  rw [← List.countP_eq_length_filter, ← heq]
  exact List.countP_lt_length_iff.mpr ⟨x, List.mem_filter.mpr ⟨hx, hg⟩, hf⟩

/-! ### Multi-step translocations and invariants -/

/-- `A` reaches `B` in `t` translocations. -/
private def ReachIn (t : ℕ) (A B : Genome) : Prop :=
  ∃ G : ℕ → Genome, G 0 = A ∧ (∀ s < t, Translocation (G s) (G (s + 1))) ∧ G t = B

private theorem reachIn_refl (A : Genome) : ReachIn 0 A A :=
  ⟨fun _ => A, rfl, fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩

private theorem reachIn_one {A B : Genome} (h : Translocation A B) : ReachIn 1 A B :=
  ⟨fun s => if s = 0 then A else B, rfl, fun s hs => by
    have : s = 0 := by omega
    subst this
    simpa using h, rfl⟩

private theorem reachIn_trans {t₁ t₂ : ℕ} {A B C : Genome}
    (h₁ : ReachIn t₁ A B) (h₂ : ReachIn t₂ B C) : ReachIn (t₁ + t₂) A C := by
  obtain ⟨G₁, h10, h1s, h1t⟩ := h₁
  obtain ⟨G₂, h20, h2s, h2t⟩ := h₂
  refine ⟨fun s => if s ≤ t₁ then G₁ s else G₂ (s - t₁), by simp [h10], fun s hs => ?_, ?_⟩
  · by_cases hlt : s < t₁
    · have hle : s ≤ t₁ := hlt.le
      have hle' : s + 1 ≤ t₁ := hlt
      simp only [hle, hle', ↓reduceIte]
      exact h1s s hlt
    · by_cases heq : s = t₁
      · subst s
        have h1 : ¬ t₁ + 1 ≤ t₁ := by omega
        simp only [le_refl, ↓reduceIte, h1, Nat.add_sub_cancel_left]
        rw [h1t, ← h20]
        exact h2s 0 (by omega)
      · have h1 : ¬ s ≤ t₁ := by omega
        have h2 : ¬ s + 1 ≤ t₁ := by omega
        simp only [h1, h2, ↓reduceIte]
        have he : s + 1 - t₁ = s - t₁ + 1 := by omega
        rw [he]
        exact h2s (s - t₁) (by omega)
  · cases t₂ with
    | zero => simpa [h1t, h20] using h2t
    | succ k =>
      have h1 : ¬ t₁ + (k + 1) ≤ t₁ := by omega
      simp only [h1, ↓reduceIte, Nat.add_sub_cancel_left, h2t]

/-- A genome has nonempty chromosomes and no repeated genes. -/
private def GenomeOk (G : Genome) : Prop :=
  (∀ X ∈ G, X ≠ []) ∧ G.flatten.Nodup

/-- `g` occurs as a length-1 chromosome `[g]` in `G`. -/
private def IsSingleton (G : Genome) (g : ℕ) : Prop := [g] ∈ G

/-- `g` is the first or last gene of a chromosome of length at least `2` in `G`. -/
private def IsEndpoint (G : Genome) (g : ℕ) : Prop :=
  ∃ X ∈ G, 2 ≤ X.length ∧ (X.head? = some g ∨ X.getLast? = some g)

/-- Two chromosomes have the same unordered pair of endpoints. -/
private def SameEndpoints (X Y : List ℕ) : Prop :=
  (X.head? = Y.head? ∧ X.getLast? = Y.getLast?) ∨
    (X.head? = Y.getLast? ∧ X.getLast? = Y.head?)

private theorem sameEndpoints_symm {X Y : List ℕ} (h : SameEndpoints X Y) : SameEndpoints Y X := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩

private theorem sameEndpoints_trans {X Y Z : List ℕ}
    (h1 : SameEndpoints X Y) (h2 : SameEndpoints Y Z) : SameEndpoints X Z := by
  rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h2 with ⟨c, d⟩ | ⟨c, d⟩
  · exact Or.inl ⟨a.trans c, b.trans d⟩
  · exact Or.inr ⟨a.trans c, b.trans d⟩
  · exact Or.inr ⟨a.trans d, b.trans c⟩
  · exact Or.inl ⟨a.trans d, b.trans c⟩

private theorem eq_of_mem_of_nodup_flatten {G : Genome} (hnd : G.flatten.Nodup)
    {X Y : List ℕ} (hX : X ∈ G) (hY : Y ∈ G) {g : ℕ} (hgX : g ∈ X) (hgY : g ∈ Y) :
    X = Y := by
  induction G with
  | nil => simp at hX
  | cons C G ih =>
    simp only [List.flatten_cons, List.nodup_append] at hnd
    rcases List.mem_cons.mp hX with rfl | hXG <;> rcases List.mem_cons.mp hY with rfl | hYG
    · rfl
    · exact absurd hgX (fun h => hnd.2.2 g h g (List.mem_flatten.mpr ⟨Y, hYG, hgY⟩) rfl)
    · exact absurd hgY (fun h => hnd.2.2 g h g (List.mem_flatten.mpr ⟨X, hXG, hgX⟩) rfl)
    · exact ih hnd.2.1 hXG hYG

private theorem idx_eq_of_mem_of_nodup_flatten {G : Genome} (hnd : G.flatten.Nodup)
    {i j : Fin G.length} {g : ℕ} (hi : g ∈ G[i.1]) (hj : g ∈ G[j.1]) : i = j := by
  induction G with
  | nil => exact Fin.elim0 i
  | cons C G ih =>
    simp only [List.flatten_cons, List.nodup_append] at hnd
    rcases i with ⟨i, hi'⟩
    rcases j with ⟨j, hj'⟩
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        exact absurd hi (fun h => hnd.2.2 g h g
          (List.mem_flatten.mpr ⟨G[j]'(by simpa using hj'), List.getElem_mem _, hj⟩) rfl)
    | succ i =>
      cases j with
      | zero =>
        exact absurd hj (fun h => hnd.2.2 g h g
          (List.mem_flatten.mpr ⟨G[i]'(by simpa using hi'), List.getElem_mem _, hi⟩) rfl)
      | succ j =>
        have := ih hnd.2.1 (i := ⟨i, by simpa using hi'⟩) (j := ⟨j, by simpa using hj'⟩) hi hj
        exact Fin.ext (congrArg Nat.succ (congrArg Fin.val this))

private theorem head?_ne_getLast? {X : List ℕ} (hnd : X.Nodup) (hlen : 2 ≤ X.length) :
    X.head? ≠ X.getLast? := by
  have hn : X ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [List.head?_eq_some_head hn, List.getLast?_eq_some_getLast hn, ne_eq,
    Option.some.injEq, hnd.head_eq_getLast_iff hn]
  rintro ⟨x, rfl⟩
  simp at hlen

private theorem exists_endpoints {X : List ℕ} (hlen : 2 ≤ X.length) :
    ∃ a b : ℕ, X.head? = some a ∧ X.getLast? = some b := by
  cases X with
  | nil => simp at hlen
  | cons a t =>
    cases t with
    | nil => simp at hlen
    | cons b r =>
      refine ⟨a, (b :: r).getLast (by simp), rfl, ?_⟩
      simp [List.getLast?_eq_some_getLast]

private theorem split_two_nonempty {X : List ℕ} (hlen : 2 ≤ X.length) :
    ∃ X₁ X₂ : List ℕ, X₁ ≠ [] ∧ X₂ ≠ [] ∧ X = X₁ ++ X₂ := by
  cases X with
  | nil => simp at hlen
  | cons a t =>
    cases t with
    | nil => simp at hlen
    | cons b r => exact ⟨[a], b :: r, by simp, by simp, rfl⟩

private theorem split_internal {X : List ℕ} {g : ℕ} (hg : g ∈ X)
    (hh : X.head? ≠ some g) (hl : X.getLast? ≠ some g) :
    ∃ U V : List ℕ, U ≠ [] ∧ V ≠ [] ∧ X = U ++ [g] ++ V := by
  obtain ⟨U, V, rfl⟩ := List.append_of_mem hg
  refine ⟨U, V, ?_, ?_, by simp⟩
  · rintro rfl
    exact hh rfl
  · rintro rfl
    exact hl (by simp)

private theorem length_le_flatten_length {G : Genome} (hne : ∀ X ∈ G, X ≠ []) :
    G.length ≤ G.flatten.length := by
  induction G with
  | nil => simp
  | cons X G ih =>
    have hX : 0 < X.length := List.length_pos_iff.mpr (hne X (by simp))
    have hG := ih fun Y hY => hne Y (by simp [hY])
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

/-! ### Characterization and invariants of one translocation -/

private def stepResult (sw : StepWitness) : Genome × Genome :=
  let ((L₁, L₂, L₃), (X₁, X₂), (Y₁, Y₂), (isPS, swapped)) := sw
  let ci := X₁ ++ X₂
  let cj := Y₁ ++ Y₂
  let ci' := if isPS then X₁ ++ Y₁.reverse else X₁ ++ Y₂
  let cj' := if isPS then X₂.reverse ++ Y₂ else Y₁ ++ X₂
  if swapped then
    (L₁ ++ [cj] ++ L₂ ++ [ci] ++ L₃, L₁ ++ [cj'] ++ L₂ ++ [ci'] ++ L₃)
  else
    (L₁ ++ [ci] ++ L₂ ++ [cj] ++ L₃, L₁ ++ [ci'] ++ L₂ ++ [cj'] ++ L₃)

private def stepOk (G : Genome) (sw : StepWitness) (G' : Genome) : Bool :=
  let ((_, _, _), (X₁, X₂), (Y₁, Y₂), (_, _)) := sw
  let (gExp, gNextExp) := stepResult sw
  !X₁.isEmpty && !X₂.isEmpty && !Y₁.isEmpty && !Y₂.isEmpty &&
    decide (G = gExp) && decide (G' = gNextExp)

private theorem translocation_iff_stepOk (G G' : Genome) :
    Translocation G G' ↔ ∃ sw : StepWitness, stepOk G sw G' = true := by
  constructor
  · rintro ⟨i, j, hij, X₁, X₂, Y₁, Y₂, hX₁, hX₂, hY₁, hY₂, hi, hj, hcase⟩
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    have hlt : i.1 < j.1 ∨ j.1 < i.1 := Nat.lt_or_gt.mp hne
    rcases hcase with rfl | rfl
    · rcases hlt with h | h
      · obtain ⟨L₁, L₂, L₃, hG, hG'⟩ :=
          split_at_two G i.2 j.2 h (X₁ ++ Y₂) (Y₁ ++ X₂)
        rw [← List.get_eq_getElem, ← List.get_eq_getElem, hi, hj] at hG
        refine ⟨((L₁, L₂, L₃), (X₁, X₂), (Y₁, Y₂), (false, false)), ?_⟩
        rw [hG']
        simp [stepOk, stepResult, hX₁, hX₂, hY₁, hY₂, hG]
      · rw [List.set_comm _ _ hne]
        obtain ⟨L₁, L₂, L₃, hG, hG'⟩ :=
          split_at_two G j.2 i.2 h (Y₁ ++ X₂) (X₁ ++ Y₂)
        rw [← List.get_eq_getElem, ← List.get_eq_getElem, hi, hj] at hG
        refine ⟨((L₁, L₂, L₃), (X₁, X₂), (Y₁, Y₂), (false, true)), ?_⟩
        rw [hG']
        simp [stepOk, stepResult, hX₁, hX₂, hY₁, hY₂, hG]
    · rcases hlt with h | h
      · obtain ⟨L₁, L₂, L₃, hG, hG'⟩ :=
          split_at_two G i.2 j.2 h (X₁ ++ Y₁.reverse) (X₂.reverse ++ Y₂)
        rw [← List.get_eq_getElem, ← List.get_eq_getElem, hi, hj] at hG
        refine ⟨((L₁, L₂, L₃), (X₁, X₂), (Y₁, Y₂), (true, false)), ?_⟩
        rw [hG']
        simp [stepOk, stepResult, hX₁, hX₂, hY₁, hY₂, hG]
      · rw [List.set_comm _ _ hne]
        obtain ⟨L₁, L₂, L₃, hG, hG'⟩ :=
          split_at_two G j.2 i.2 h (X₂.reverse ++ Y₂) (X₁ ++ Y₁.reverse)
        rw [← List.get_eq_getElem, ← List.get_eq_getElem, hi, hj] at hG
        refine ⟨((L₁, L₂, L₃), (X₁, X₂), (Y₁, Y₂), (true, true)), ?_⟩
        rw [hG']
        simp [stepOk, stepResult, hX₁, hX₂, hY₁, hY₂, hG]
  · rintro ⟨⟨⟨L₁, L₂, L₃⟩, ⟨X₁, X₂⟩, ⟨Y₁, Y₂⟩, ⟨isPS, swapped⟩⟩, hok⟩
    simp only [stepOk, stepResult, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at hok
    obtain ⟨⟨⟨⟨⟨hX₁, hX₂⟩, hY₁⟩, hY₂⟩, hG⟩, hG'⟩ := hok
    cases swapped with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hG hG'
      subst hG hG'
      let i : Fin (L₁ ++ [X₁ ++ X₂] ++ L₂ ++ [Y₁ ++ Y₂] ++ L₃).length :=
        ⟨L₁.length, by simp⟩
      let j : Fin (L₁ ++ [X₁ ++ X₂] ++ L₂ ++ [Y₁ ++ Y₂] ++ L₃).length :=
        ⟨L₁.length + 1 + L₂.length, by simp; omega⟩
      refine ⟨i, j, by simp [i, j, Fin.ext_iff]; omega, X₁, X₂, Y₁, Y₂, hX₁, hX₂, hY₁, hY₂,
        getElem_split_fst L₁ L₂ L₃ _ _, getElem_split_snd L₁ L₂ L₃ _ _, ?_⟩
      cases isPS with
      | false =>
        left
        exact (set_set_split L₁ L₂ L₃ (X₁ ++ X₂) (Y₁ ++ Y₂) (X₁ ++ Y₂) (Y₁ ++ X₂)).symm
      | true =>
        right
        exact (set_set_split L₁ L₂ L₃ (X₁ ++ X₂) (Y₁ ++ Y₂)
          (X₁ ++ Y₁.reverse) (X₂.reverse ++ Y₂)).symm
    | true =>
      simp only [↓reduceIte, decide_eq_true_eq] at hG hG'
      subst hG hG'
      let j : Fin (L₁ ++ [Y₁ ++ Y₂] ++ L₂ ++ [X₁ ++ X₂] ++ L₃).length :=
        ⟨L₁.length, by simp⟩
      let i : Fin (L₁ ++ [Y₁ ++ Y₂] ++ L₂ ++ [X₁ ++ X₂] ++ L₃).length :=
        ⟨L₁.length + 1 + L₂.length, by simp; omega⟩
      have hij : i ≠ j := by simp [i, j, Fin.ext_iff]; omega
      refine ⟨i, j, hij, X₁, X₂, Y₁, Y₂, hX₁, hX₂, hY₁, hY₂,
        getElem_split_snd L₁ L₂ L₃ _ _, getElem_split_fst L₁ L₂ L₃ _ _, ?_⟩
      cases isPS with
      | false =>
        left
        rw [List.set_comm _ _ (fun h => hij (Fin.ext h))]
        exact (set_set_split L₁ L₂ L₃ (Y₁ ++ Y₂) (X₁ ++ X₂) (Y₁ ++ X₂) (X₁ ++ Y₂)).symm
      | true =>
        right
        rw [List.set_comm _ _ (fun h => hij (Fin.ext h))]
        exact (set_set_split L₁ L₂ L₃ (Y₁ ++ Y₂) (X₁ ++ X₂)
          (X₂.reverse ++ Y₂) (X₁ ++ Y₁.reverse)).symm

private theorem perm_four_pp (X₁ X₂ Y₁ Y₂ : List ℕ) :
    ((X₁ ++ Y₂) ++ (Y₁ ++ X₂)).Perm ((X₁ ++ X₂) ++ (Y₁ ++ Y₂)) := by
  have h1 : (Y₂ ++ (Y₁ ++ X₂)).Perm ((Y₁ ++ X₂) ++ Y₂) := List.perm_append_comm
  have h2 : (Y₁ ++ X₂).Perm (X₂ ++ Y₁) := List.perm_append_comm
  have h3 : ((Y₁ ++ X₂) ++ Y₂).Perm ((X₂ ++ Y₁) ++ Y₂) := h2.append_right Y₂
  have h4 : (X₁ ++ (Y₂ ++ (Y₁ ++ X₂))).Perm (X₁ ++ ((X₂ ++ Y₁) ++ Y₂)) :=
    (h1.trans h3).append_left X₁
  simpa [List.append_assoc] using h4

private theorem perm_four_ps (X₁ X₂ Y₁ Y₂ : List ℕ) :
    ((X₁ ++ Y₁.reverse) ++ (X₂.reverse ++ Y₂)).Perm ((X₁ ++ X₂) ++ (Y₁ ++ Y₂)) := by
  have h1 : (X₁ ++ Y₁.reverse).Perm (X₁ ++ Y₁) :=
    List.Perm.append_left X₁ (List.reverse_perm Y₁)
  have h2 : (X₂.reverse ++ Y₂).Perm (X₂ ++ Y₂) :=
    List.Perm.append_right Y₂ (List.reverse_perm X₂)
  have h3 : ((X₁ ++ Y₁) ++ (X₂ ++ Y₂)).Perm ((X₁ ++ X₂) ++ (Y₁ ++ Y₂)) := by
    have hcomm : ((Y₁ ++ X₂) ++ Y₂).Perm ((X₂ ++ Y₁) ++ Y₂) :=
      List.perm_append_comm.append_right Y₂
    simpa [List.append_assoc] using hcomm.append_left X₁
  exact (h1.append h2).trans h3

private theorem perm_split_flatten (L₁ L₂ L₃ : Genome) (a b u v : List ℕ)
    (h : (u ++ v).Perm (a ++ b)) :
    (L₁ ++ [u] ++ L₂ ++ [v] ++ L₃).flatten.Perm (L₁ ++ [a] ++ L₂ ++ [b] ++ L₃).flatten := by
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
  have rearrange (x y : List ℕ) :
      (L₁.flatten ++ x ++ L₂.flatten ++ y ++ L₃.flatten).Perm
        ((x ++ y) ++ (L₁.flatten ++ L₂.flatten ++ L₃.flatten)) := by
    have h1 : (L₁.flatten ++ x).Perm (x ++ L₁.flatten) := List.perm_append_comm
    have h2 : (L₁.flatten ++ x ++ L₂.flatten).Perm (x ++ (L₁.flatten ++ L₂.flatten)) := by
      simpa [List.append_assoc] using h1.append_right L₂.flatten
    have h3 : ((L₁.flatten ++ L₂.flatten) ++ y).Perm (y ++ (L₁.flatten ++ L₂.flatten)) :=
      List.perm_append_comm
    have h4 : (x ++ ((L₁.flatten ++ L₂.flatten) ++ y)).Perm
        (x ++ (y ++ (L₁.flatten ++ L₂.flatten))) := h3.append_left x
    have h5 : (L₁.flatten ++ x ++ L₂.flatten ++ y).Perm
        ((x ++ y) ++ (L₁.flatten ++ L₂.flatten)) := by
      have h2' := h2.append_right y
      simp only [List.append_assoc] at h2' h4 ⊢
      exact h2'.trans h4
    simpa [List.append_assoc] using h5.append_right L₃.flatten
  exact (rearrange u v).trans ((h.append_right _).trans (rearrange a b).symm)

private theorem isEndpoint_split_iff (L₁ L₂ L₃ : Genome) (a b u v : List ℕ) (g : ℕ)
    (ha : 2 ≤ a.length) (hb : 2 ≤ b.length) (hu : 2 ≤ u.length) (hv : 2 ≤ v.length)
    (heq : (u.head? = some g ∨ u.getLast? = some g ∨ v.head? = some g ∨ v.getLast? = some g) ↔
      (a.head? = some g ∨ a.getLast? = some g ∨ b.head? = some g ∨ b.getLast? = some g)) :
    IsEndpoint (L₁ ++ [u] ++ L₂ ++ [v] ++ L₃) g ↔ IsEndpoint (L₁ ++ [a] ++ L₂ ++ [b] ++ L₃) g := by
  have hmem (x y : List ℕ) (hx : 2 ≤ x.length) (hy : 2 ≤ y.length) :
      IsEndpoint (L₁ ++ [x] ++ L₂ ++ [y] ++ L₃) g ↔
        (∃ X ∈ L₁ ++ L₂ ++ L₃, 2 ≤ X.length ∧ (X.head? = some g ∨ X.getLast? = some g)) ∨
          (x.head? = some g ∨ x.getLast? = some g ∨ y.head? = some g ∨ y.getLast? = some g) := by
    constructor
    · rintro ⟨X, hX, hl, hp⟩
      simp only [List.mem_append, List.mem_singleton] at hX
      rcases hX with (((h | rfl) | h) | rfl) | h
      · exact Or.inl ⟨X, by simp [h], hl, hp⟩
      · exact Or.inr (by tauto)
      · exact Or.inl ⟨X, by simp [h], hl, hp⟩
      · exact Or.inr (by tauto)
      · exact Or.inl ⟨X, by simp [h], hl, hp⟩
    · rintro (⟨X, hX, hl, hp⟩ | h)
      · simp only [List.mem_append] at hX
        rcases hX with (h | h) | h
        · exact ⟨X, by simp [h], hl, hp⟩
        · exact ⟨X, by simp [h], hl, hp⟩
        · exact ⟨X, by simp [h], hl, hp⟩
      · rcases h with h | h | h | h
        · exact ⟨x, by simp, hx, Or.inl h⟩
        · exact ⟨x, by simp, hx, Or.inr h⟩
        · exact ⟨y, by simp, hy, Or.inl h⟩
        · exact ⟨y, by simp, hy, Or.inr h⟩
  rw [hmem u v hu hv, hmem a b ha hb, heq]

private theorem translocation_invariants {G G' : Genome} (ht : Translocation G G') :
    G'.length = G.length ∧
    G'.flatten.Perm G.flatten ∧
    ((∀ X ∈ G, X ≠ []) → ∀ X ∈ G', X ≠ []) ∧
    (∀ g, IsSingleton G' g ↔ IsSingleton G g) ∧
    (∀ g, IsEndpoint G' g ↔ IsEndpoint G g) ∧
    (∃ i j : Fin G.length, i ≠ j ∧ 2 ≤ G[i.1].length ∧ 2 ≤ G[j.1].length) ∧
    (∃ i j : Fin G'.length, i ≠ j ∧ 2 ≤ G'[i.1].length ∧ 2 ≤ G'[j.1].length) := by
  obtain ⟨⟨⟨L₁, L₂, L₃⟩, ⟨X₁, X₂⟩, ⟨Y₁, Y₂⟩, ⟨isPS, swapped⟩⟩, hok⟩ :=
    (translocation_iff_stepOk G G').mp ht
  simp only [stepOk, stepResult, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hok
  obtain ⟨⟨⟨⟨⟨hX₁, hX₂⟩, hY₁⟩, hY₂⟩, hG⟩, hG'⟩ := hok
  have h1p : 0 < X₁.length := List.length_pos_iff.mpr hX₁
  have h2p : 0 < X₂.length := List.length_pos_iff.mpr hX₂
  have h3p : 0 < Y₁.length := List.length_pos_iff.mpr hY₁
  have h4p : 0 < Y₂.length := List.length_pos_iff.mpr hY₂
  have hci : 2 ≤ (X₁ ++ X₂).length := by simp; omega
  have hcj : 2 ≤ (Y₁ ++ Y₂).length := by simp; omega
  have hpp1 : 2 ≤ (X₁ ++ Y₂).length := by simp; omega
  have hpp2 : 2 ≤ (Y₁ ++ X₂).length := by simp; omega
  have hps1 : 2 ≤ (X₁ ++ Y₁.reverse).length := by simp; omega
  have hps2 : 2 ≤ (X₂.reverse ++ Y₂).length := by simp; omega
  have hne_of (a b : List ℕ) (ha : a ≠ []) : a ++ b ≠ [] := by
    intro h; exact ha (List.append_eq_nil_iff.mp h).1
  have hrev_ne (a : List ℕ) (ha : a ≠ []) : a.reverse ≠ [] := by simpa using ha
  have hend_eq (g : ℕ) :
      let ci := X₁ ++ X₂
      let cj := Y₁ ++ Y₂
      let ci' := if isPS then X₁ ++ Y₁.reverse else X₁ ++ Y₂
      let cj' := if isPS then X₂.reverse ++ Y₂ else Y₁ ++ X₂
      (ci'.head? = some g ∨ ci'.getLast? = some g ∨ cj'.head? = some g ∨ cj'.getLast? = some g) ↔
      (ci.head? = some g ∨ ci.getLast? = some g ∨ cj.head? = some g ∨ cj.getLast? = some g) := by
    cases isPS <;> simp only [Bool.false_eq_true, ↓reduceIte,
      List.head?_append_of_ne_nil _ hX₁, List.head?_append_of_ne_nil _ hY₁,
      List.head?_append_of_ne_nil _ (hrev_ne X₂ hX₂),
      List.getLast?_append_of_ne_nil _ hX₂, List.getLast?_append_of_ne_nil _ hY₂,
      List.getLast?_append_of_ne_nil _ (hrev_ne Y₁ hY₁),
      List.head?_reverse, List.getLast?_reverse] <;> tauto
  cases swapped with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hG hG'
    subst hG hG'
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply perm_split_flatten
      cases isPS with
      | false => exact perm_four_pp X₁ X₂ Y₁ Y₂
      | true => exact perm_four_ps X₁ X₂ Y₁ Y₂
    · intro hne X hX
      simp only [List.mem_append, List.mem_singleton] at hX
      rcases hX with (((h | rfl) | h) | rfl) | h
      · exact hne X (by simp [h])
      · cases isPS <;> exact hne_of _ _ hX₁
      · exact hne X (by simp [h])
      · cases isPS
        · exact hne_of _ _ hY₁
        · exact hne_of _ _ (hrev_ne X₂ hX₂)
      · exact hne X (by simp [h])
    · intro g
      have hns (W : List ℕ) (hW : 2 ≤ W.length) : [g] ≠ W := fun h => by
        have := congrArg List.length h; simp at this; omega
      have hci' : 2 ≤ (if isPS then X₁ ++ Y₁.reverse else X₁ ++ Y₂).length := by
        cases isPS <;> assumption
      have hcj' : 2 ≤ (if isPS then X₂.reverse ++ Y₂ else Y₁ ++ X₂).length := by
        cases isPS <;> assumption
      simp [IsSingleton, hns _ hci, hns _ hcj, hns _ hci', hns _ hcj']
    · intro g
      have hci' : 2 ≤ (if isPS then X₁ ++ Y₁.reverse else X₁ ++ Y₂).length := by
        cases isPS <;> assumption
      have hcj' : 2 ≤ (if isPS then X₂.reverse ++ Y₂ else Y₁ ++ X₂).length := by
        cases isPS <;> assumption
      exact isEndpoint_split_iff L₁ L₂ L₃ _ _ _ _ g hci hcj hci' hcj' (hend_eq g)
    · refine ⟨⟨L₁.length, by simp⟩, ⟨L₁.length + 1 + L₂.length, by simp; omega⟩,
        by simp [Fin.ext_iff]; omega, ?_, ?_⟩
      · rw [getElem_split_fst]; exact hci
      · rw [getElem_split_snd]; exact hcj
    · refine ⟨⟨L₁.length, by simp⟩, ⟨L₁.length + 1 + L₂.length, by simp; omega⟩,
        by simp [Fin.ext_iff]; omega, ?_, ?_⟩
      · rw [getElem_split_fst]; cases isPS <;> assumption
      · rw [getElem_split_snd]; cases isPS <;> assumption
  | true =>
    simp only [↓reduceIte, decide_eq_true_eq] at hG hG'
    subst hG hG'
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply perm_split_flatten
      cases isPS with
      | false =>
        exact List.perm_append_comm.trans ((perm_four_pp X₁ X₂ Y₁ Y₂).trans List.perm_append_comm)
      | true =>
        exact List.perm_append_comm.trans ((perm_four_ps X₁ X₂ Y₁ Y₂).trans List.perm_append_comm)
    · intro hne X hX
      simp only [List.mem_append, List.mem_singleton] at hX
      rcases hX with (((h | rfl) | h) | rfl) | h
      · exact hne X (by simp [h])
      · cases isPS
        · exact hne_of _ _ hY₁
        · exact hne_of _ _ (hrev_ne X₂ hX₂)
      · exact hne X (by simp [h])
      · cases isPS <;> exact hne_of _ _ hX₁
      · exact hne X (by simp [h])
    · intro g
      have hns (W : List ℕ) (hW : 2 ≤ W.length) : [g] ≠ W := fun h => by
        have := congrArg List.length h; simp at this; omega
      have hci' : 2 ≤ (if isPS then X₁ ++ Y₁.reverse else X₁ ++ Y₂).length := by
        cases isPS <;> assumption
      have hcj' : 2 ≤ (if isPS then X₂.reverse ++ Y₂ else Y₁ ++ X₂).length := by
        cases isPS <;> assumption
      simp [IsSingleton, hns _ hci, hns _ hcj, hns _ hci', hns _ hcj']
    · intro g
      have hci' : 2 ≤ (if isPS then X₁ ++ Y₁.reverse else X₁ ++ Y₂).length := by
        cases isPS <;> assumption
      have hcj' : 2 ≤ (if isPS then X₂.reverse ++ Y₂ else Y₁ ++ X₂).length := by
        cases isPS <;> assumption
      have he := hend_eq g
      dsimp only at he
      have or4_swap {p q r s : Prop} : (p ∨ q ∨ r ∨ s) → (r ∨ s ∨ p ∨ q) := fun h => by
        rcases h with h | h | h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      exact isEndpoint_split_iff L₁ L₂ L₃ _ _ _ _ g hcj hci hcj' hci'
        ⟨fun h => or4_swap (he.mp (or4_swap h)), fun h => or4_swap (he.mpr (or4_swap h))⟩
    · refine ⟨⟨L₁.length, by simp⟩, ⟨L₁.length + 1 + L₂.length, by simp; omega⟩,
        by simp [Fin.ext_iff]; omega, ?_, ?_⟩
      · rw [getElem_split_fst]; exact hcj
      · rw [getElem_split_snd]; exact hci
    · cases isPS
      · refine ⟨⟨L₁.length, by simp⟩, ⟨L₁.length + 1 + L₂.length, by simp; omega⟩,
          by simp [Fin.ext_iff]; omega, ?_, ?_⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, getElem_split_fst]; exact hpp2
        · simp only [Bool.false_eq_true, ↓reduceIte, getElem_split_snd]; exact hpp1
      · refine ⟨⟨L₁.length, by simp⟩, ⟨L₁.length + 1 + L₂.length, by simp; omega⟩,
          by simp [Fin.ext_iff]; omega, ?_, ?_⟩
        · simp only [↓reduceIte, getElem_split_fst]; exact hps2
        · simp only [↓reduceIte, getElem_split_snd]; exact hps1

private theorem reachIn_invariants {t : ℕ} {A G : Genome} (h : ReachIn t A G) :
    G.length = A.length ∧
    G.flatten.Perm A.flatten ∧
    ((∀ X ∈ A, X ≠ []) → ∀ X ∈ G, X ≠ []) ∧
    (∀ g, IsSingleton G g ↔ IsSingleton A g) ∧
    (∀ g, IsEndpoint G g ↔ IsEndpoint A g) := by
  obtain ⟨seq, h0, hstep, ht⟩ := h
  subst h0 ht
  induction t with
  | zero => exact ⟨rfl, List.Perm.refl _, id, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  | succ t ih =>
    have hprev := ih (fun s hs => hstep s (Nat.lt_succ_of_lt hs))
    have hlast := translocation_invariants (hstep t (Nat.lt_succ_self t))
    exact ⟨hlast.1.trans hprev.1, hlast.2.1.trans hprev.2.1,
      fun hne => hlast.2.2.1 (hprev.2.2.1 hne),
      fun g => (hlast.2.2.2.1 g).trans (hprev.2.2.2.1 g),
      fun g => (hlast.2.2.2.2.1 g).trans (hprev.2.2.2.2 g)⟩

private theorem genomeIdentical_invariants {G B : Genome} (h : GenomeIdentical G B) :
    (∀ g, IsSingleton G g ↔ IsSingleton B g) ∧
    (∀ g, IsEndpoint G g ↔ IsEndpoint B g) := by
  constructor
  · intro g
    constructor
    · intro hg
      obtain ⟨Y, hYB, hci⟩ := h.1 [g] hg
      rcases hci with h1 | h1
      · simpa [IsSingleton, ← h1] using hYB
      · have hY : Y = [g] := by simpa using congrArg List.reverse h1.symm
        simpa [IsSingleton, ← hY] using hYB
    · intro hg
      obtain ⟨X, hXG, hci⟩ := h.2 [g] hg
      rcases hci with rfl | rfl <;> simpa [IsSingleton] using hXG
  · intro g
    constructor
    · rintro ⟨X, hXG, hlen, hp⟩
      obtain ⟨Y, hYB, hci⟩ := h.1 X hXG
      rcases hci with rfl | rfl
      · exact ⟨X, hYB, hlen, hp⟩
      · refine ⟨Y, hYB, by simpa using hlen, ?_⟩
        simpa [List.head?_reverse, List.getLast?_reverse, or_comm] using hp
    · rintro ⟨Y, hYB, hlen, hp⟩
      obtain ⟨X, hXG, hci⟩ := h.2 Y hYB
      rcases hci with rfl | rfl
      · exact ⟨X, hXG, hlen, hp⟩
      · refine ⟨Y.reverse, hXG, by simpa using hlen, ?_⟩
        simpa [List.head?_reverse, List.getLast?_reverse, or_comm] using hp

/-! ### Three translocation primitives -/

private theorem translocation_pair_endpoints {G : Genome} {i j : Fin G.length} (hij : i ≠ j)
    (hi : 2 ≤ G[i.1].length) (hj : 2 ≤ G[j.1].length) {u v : ℕ}
    (hu : G[i.1].head? = some u ∨ G[i.1].getLast? = some u)
    (hv : G[j.1].head? = some v ∨ G[j.1].getLast? = some v) :
    ∃ G' : Genome, Translocation G G' ∧
      (∀ X ∈ G, X ≠ G[i.1] → X ≠ G[j.1] → X ∈ G') ∧
      ∃ Z ∈ G', 2 ≤ Z.length ∧
        ((Z.head? = some u ∧ Z.getLast? = some v) ∨ (Z.head? = some v ∧ Z.getLast? = some u)) := by
  obtain ⟨X₁, X₂, hX₁, hX₂, hXi⟩ := split_two_nonempty hi
  obtain ⟨Y₁, Y₂, hY₁, hY₂, hYj⟩ := split_two_nonempty hj
  have h1p : 0 < X₁.length := List.length_pos_iff.mpr hX₁
  have h2p : 0 < X₂.length := List.length_pos_iff.mpr hX₂
  have h3p : 0 < Y₁.length := List.length_pos_iff.mpr hY₁
  have h4p : 0 < Y₂.length := List.length_pos_iff.mpr hY₂
  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  have hkeep (U V : List ℕ) : ∀ X ∈ G, X ≠ G[i.1] → X ≠ G[j.1] →
      X ∈ (G.set i.1 U).set j.1 V := by
    intro X hXG hneI hneJ
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hXG
    have hki : k ≠ i.1 := fun h => hneI (by subst h; rfl)
    have hkj : k ≠ j.1 := fun h => hneJ (by subst h; rfl)
    have hk' : k < ((G.set i.1 U).set j.1 V).length := by simp [hk]
    have hget : ((G.set i.1 U).set j.1 V)[k]'hk' = G[k] := by
      rw [List.getElem_set_ne (Ne.symm hkj), List.getElem_set_ne (Ne.symm hki)]
    rw [← hget]
    exact List.getElem_mem hk'
  have hmemI (U V : List ℕ) : U ∈ (G.set i.1 U).set j.1 V := by
    have hi' : i.1 < ((G.set i.1 U).set j.1 V).length := by simp [i.2]
    have hget : ((G.set i.1 U).set j.1 V)[i.1]'hi' = U := by
      rw [List.getElem_set_ne (Ne.symm hne), List.getElem_set_self]
    have hmem := List.getElem_mem hi'
    rwa [hget] at hmem
  have hmemJ (U V : List ℕ) : V ∈ (G.set i.1 U).set j.1 V := by
    have hj' : j.1 < ((G.set i.1 U).set j.1 V).length := by simp [j.2]
    have hget : ((G.set i.1 U).set j.1 V)[j.1]'hj' = V := by
      rw [List.getElem_set_self]
    have hmem := List.getElem_mem hj'
    rwa [hget] at hmem
  rw [hXi, List.head?_append_of_ne_nil _ hX₁, List.getLast?_append_of_ne_nil _ hX₂] at hu
  rw [hYj, List.head?_append_of_ne_nil _ hY₁, List.getLast?_append_of_ne_nil _ hY₂] at hv
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · -- head X₁ = u, head Y₁ = v: prefix-suffix puts X₁ ++ Y₁.reverse at i
    refine ⟨(G.set i.1 (X₁ ++ Y₁.reverse)).set j.1 (X₂.reverse ++ Y₂),
      ⟨i, j, hij, X₁, X₂, Y₁, Y₂, hX₁, hX₂, hY₁, hY₂, hXi, hYj, Or.inr rfl⟩,
      hkeep _ _, X₁ ++ Y₁.reverse, hmemI _ _, by simp; omega, Or.inl ⟨?_, ?_⟩⟩
    · rw [List.head?_append_of_ne_nil _ hX₁, hu]
    · rw [List.getLast?_append_of_ne_nil _ (by simpa using hY₁), List.getLast?_reverse, hv]
  · -- head X₁ = u, last Y₂ = v: prefix-prefix puts X₁ ++ Y₂ at i
    refine ⟨(G.set i.1 (X₁ ++ Y₂)).set j.1 (Y₁ ++ X₂),
      ⟨i, j, hij, X₁, X₂, Y₁, Y₂, hX₁, hX₂, hY₁, hY₂, hXi, hYj, Or.inl rfl⟩,
      hkeep _ _, X₁ ++ Y₂, hmemI _ _, by simp; omega, Or.inl ⟨?_, ?_⟩⟩
    · rw [List.head?_append_of_ne_nil _ hX₁, hu]
    · rw [List.getLast?_append_of_ne_nil _ hY₂, hv]
  · -- last X₂ = u, head Y₁ = v: prefix-prefix puts Y₁ ++ X₂ at j
    refine ⟨(G.set i.1 (X₁ ++ Y₂)).set j.1 (Y₁ ++ X₂),
      ⟨i, j, hij, X₁, X₂, Y₁, Y₂, hX₁, hX₂, hY₁, hY₂, hXi, hYj, Or.inl rfl⟩,
      hkeep _ _, Y₁ ++ X₂, hmemJ _ _, by simp; omega, Or.inr ⟨?_, ?_⟩⟩
    · rw [List.head?_append_of_ne_nil _ hY₁, hv]
    · rw [List.getLast?_append_of_ne_nil _ hX₂, hu]
  · -- last X₂ = u, last Y₂ = v: prefix-suffix puts X₂.reverse ++ Y₂ at j
    refine ⟨(G.set i.1 (X₁ ++ Y₁.reverse)).set j.1 (X₂.reverse ++ Y₂),
      ⟨i, j, hij, X₁, X₂, Y₁, Y₂, hX₁, hX₂, hY₁, hY₂, hXi, hYj, Or.inr rfl⟩,
      hkeep _ _, X₂.reverse ++ Y₂, hmemJ _ _, by simp; omega, Or.inl ⟨?_, ?_⟩⟩
    · rw [List.head?_append_of_ne_nil _ (by simpa using hX₂), List.head?_reverse, hu]
    · rw [List.getLast?_append_of_ne_nil _ hY₂, hv]

private theorem reachIn_move_gene {G : Genome} {i j : Fin G.length} (hij : i ≠ j)
    {U V W₁ W₂ : List ℕ} {g : ℕ} (hU : U ≠ []) (hV : V ≠ []) (hW₁ : W₁ ≠ []) (hW₂ : W₂ ≠ [])
    (hgi : G[i.1] = U ++ [g] ++ V) (hgj : G[j.1] = W₁ ++ W₂) :
    ReachIn 2 G ((G.set i.1 (U ++ V)).set j.1 (W₁ ++ [g] ++ W₂)) := by
  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  let G₁ := (G.set i.1 (U ++ W₂)).set j.1 (W₁ ++ ([g] ++ V))
  have hlen1 : G₁.length = G.length := by simp [G₁]
  have hstep1 : Translocation G G₁ :=
    ⟨i, j, hij, U, [g] ++ V, W₁, W₂, hU, by simp, hW₁, hW₂, by simpa [List.append_assoc] using hgi,
      hgj, Or.inl rfl⟩
  let i₁ : Fin G₁.length := ⟨i.1, by rw [hlen1]; exact i.2⟩
  let j₁ : Fin G₁.length := ⟨j.1, by rw [hlen1]; exact j.2⟩
  have hij1 : i₁ ≠ j₁ := fun h => hne (congrArg (fun k : Fin G₁.length => k.1) h)
  have hG1i : G₁.get i₁ = U ++ W₂ := by
    simp only [List.get_eq_getElem, i₁, G₁]
    rw [List.getElem_set_ne (Ne.symm hne), List.getElem_set_self]
  have hG1j : G₁.get j₁ = (W₁ ++ [g]) ++ V := by
    simp only [List.get_eq_getElem, j₁, G₁, List.append_assoc]
    rw [List.getElem_set_self]
  have heq : (G₁.set i₁.1 (U ++ V)).set j₁.1 ((W₁ ++ [g]) ++ W₂) =
      (G.set i.1 (U ++ V)).set j.1 (W₁ ++ [g] ++ W₂) := by
    simp only [i₁, j₁, G₁]
    rw [List.set_comm _ _ (Ne.symm hne), List.set_set, List.set_set]
  have hstep2 : Translocation G₁ ((G.set i.1 (U ++ V)).set j.1 (W₁ ++ [g] ++ W₂)) :=
    ⟨i₁, j₁, hij1, U, W₂, W₁ ++ [g], V, hU, hW₂, by simp, hV, hG1i, hG1j, Or.inl heq.symm⟩
  exact reachIn_trans (reachIn_one hstep1) (reachIn_one hstep2)

private theorem reachIn_reposition_gene {G : Genome} {i j : Fin G.length} (hij : i ≠ j)
    {P U V : List ℕ} {g : ℕ} (hP : P ≠ []) (hV : V ≠ [])
    (hgi : G[i.1] = P ++ U ++ [g] ++ V) (hj : 2 ≤ G[j.1].length) :
    ReachIn 4 G (G.set i.1 (P ++ [g] ++ U ++ V)) := by
  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  obtain ⟨W₁, W₂, hW₁, hW₂, hgj⟩ := split_two_nonempty hj
  have h1 : ReachIn 2 G ((G.set i.1 ((P ++ U) ++ V)).set j.1 (W₁ ++ [g] ++ W₂)) :=
    reachIn_move_gene hij (by simp [hP]) hV hW₁ hW₂ (by simpa [List.append_assoc] using hgi) hgj
  let G₁ := (G.set i.1 ((P ++ U) ++ V)).set j.1 (W₁ ++ [g] ++ W₂)
  have hlen1 : G₁.length = G.length := by simp [G₁]
  let i₁ : Fin G₁.length := ⟨i.1, by rw [hlen1]; exact i.2⟩
  let j₁ : Fin G₁.length := ⟨j.1, by rw [hlen1]; exact j.2⟩
  have hji1 : j₁ ≠ i₁ := fun h => hne (congrArg Fin.val h).symm
  have hG1j : G₁[j₁.1] = W₁ ++ [g] ++ W₂ := by
    simp only [j₁, G₁]
    rw [List.getElem_set_self]
  have hG1i : G₁[i₁.1] = P ++ (U ++ V) := by
    simp only [i₁, G₁, List.append_assoc]
    rw [List.getElem_set_ne (Ne.symm hne), List.getElem_set_self]
  have h2 : ReachIn 2 G₁ ((G₁.set j₁.1 (W₁ ++ W₂)).set i₁.1 (P ++ [g] ++ (U ++ V))) :=
    reachIn_move_gene hji1 hW₁ hW₂ hP (by simp [hV]) hG1j hG1i
  have heq : (G₁.set j₁.1 (W₁ ++ W₂)).set i₁.1 (P ++ [g] ++ (U ++ V)) =
      G.set i.1 (P ++ [g] ++ U ++ V) := by
    simp only [i₁, j₁, G₁, List.append_assoc]
    rw [List.set_set, ← hgj, List.set_comm _ _ hne, List.set_getElem_self, List.set_set]
  rw [heq] at h2
  exact reachIn_trans h1 h2

/-! ### Three-phase constructive diameter bound -/

open Classical in
private noncomputable def unmatchedCount (G B : Genome) : ℕ :=
  (B.filter fun Y => decide (2 ≤ Y.length ∧
    ¬ ∃ X ∈ G, 2 ≤ X.length ∧ SameEndpoints X Y)).length

open Classical in
private noncomputable def misplacedCount (G B : Genome) : ℕ :=
  (B.flatten.filter fun g => decide (∃ X ∈ G, ∃ Y ∈ B, 2 ≤ X.length ∧ 2 ≤ Y.length ∧
    SameEndpoints X Y ∧ g ∈ X ∧ g ∉ Y)).length

private theorem phase1_endpoints (B : Genome) (hBok : GenomeOk B) :
    ∀ m (G : Genome),
      GenomeOk G → G.flatten.Perm B.flatten →
      (∀ g, IsSingleton G g ↔ IsSingleton B g) →
      (∀ g, IsEndpoint G g ↔ IsEndpoint B g) →
      unmatchedCount G B = m →
      ∃ t ≤ m, ∃ G₁ : Genome, ReachIn t G G₁ ∧
        ∀ Y ∈ B, 2 ≤ Y.length → ∃ X ∈ G₁, 2 ≤ X.length ∧ SameEndpoints X Y := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro G hGok hPerm hSing hEnd hm
    classical
    by_cases hall : ∀ Y ∈ B, 2 ≤ Y.length → ∃ X ∈ G, 2 ≤ X.length ∧ SameEndpoints X Y
    · exact ⟨0, Nat.zero_le _, G, reachIn_refl G, hall⟩
    · push Not at hall
      obtain ⟨Y, hYB, hYlen, hYnone⟩ := hall
      obtain ⟨u, v, huY, hvY⟩ := exists_endpoints hYlen
      have huEnd : IsEndpoint G u := (hEnd u).mpr ⟨Y, hYB, hYlen, Or.inl huY⟩
      have hvEnd : IsEndpoint G v := (hEnd v).mpr ⟨Y, hYB, hYlen, Or.inr hvY⟩
      obtain ⟨Xi, hXiG, hXilen, huXi⟩ := huEnd
      obtain ⟨Xj, hXjG, hXjlen, hvXj⟩ := hvEnd
      obtain ⟨i, hi, hGi⟩ := List.getElem_of_mem hXiG
      obtain ⟨j, hj, hGj⟩ := List.getElem_of_mem hXjG
      have hij : (⟨i, hi⟩ : Fin G.length) ≠ ⟨j, hj⟩ := by
        intro heq
        have hij' : i = j := congrArg Fin.val heq
        subst hij'
        have hEq : Xi = Xj := hGi.symm.trans hGj
        subst hEq
        have huv : u ≠ v := by
          intro h
          subst h
          have hndY := (List.nodup_flatten.mp hBok.2).1 _ hYB
          exact head?_ne_getLast? hndY hYlen (huY.trans hvY.symm)
        have hsame : SameEndpoints Xi Y := by
          rcases huXi with h1 | h1 <;> rcases hvXj with h2 | h2
          · exact absurd (Option.some.inj (h1.symm.trans h2)) huv
          · exact Or.inl ⟨h1.trans huY.symm, h2.trans hvY.symm⟩
          · exact Or.inr ⟨h2.trans hvY.symm, h1.trans huY.symm⟩
          · exact absurd (Option.some.inj (h1.symm.trans h2)) huv
        exact hYnone Xi hXiG hXilen hsame
      rw [← hGi] at hXilen huXi
      rw [← hGj] at hXjlen hvXj
      obtain ⟨G', htr, hkeep, Z, hZG', hZlen, hZuv⟩ :=
        translocation_pair_endpoints hij hXilen hXjlen huXi hvXj
      have hinv := translocation_invariants htr
      have hG'ok : GenomeOk G' :=
        ⟨hinv.2.2.1 hGok.1, (List.Perm.nodup_iff hinv.2.1).mpr hGok.2⟩
      have hPerm' : G'.flatten.Perm B.flatten := hinv.2.1.trans hPerm
      have hSing' : ∀ g, IsSingleton G' g ↔ IsSingleton B g :=
        fun g => (hinv.2.2.2.1 g).trans (hSing g)
      have hEnd' : ∀ g, IsEndpoint G' g ↔ IsEndpoint B g :=
        fun g => (hinv.2.2.2.2.1 g).trans (hEnd g)
      have hZsame : SameEndpoints Z Y := by
        rcases hZuv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1.trans huY.symm, h2.trans hvY.symm⟩
        · exact Or.inr ⟨h1.trans hvY.symm, h2.trans huY.symm⟩
      have hlt : unmatchedCount G' B < m := by
        rw [← hm]
        unfold unmatchedCount
        apply filter_length_lt
        · intro Y' hY'B htrue
          simp only [decide_eq_true_eq] at htrue ⊢
          obtain ⟨hY'len, hnone'⟩ := htrue
          refine ⟨hY'len, fun ⟨X, hXG, hXlen, hsame⟩ => hnone' ?_⟩
          have hneI : X ≠ G[i] := by
            intro hEq
            subst hEq
            have huin : u ∈ Y' := by
              rcases huXi with h1 | h1 <;> rcases hsame with ⟨a, b⟩ | ⟨a, b⟩
              · exact List.mem_of_mem_head? (a.symm.trans h1)
              · exact List.mem_of_mem_getLast? (a.symm.trans h1)
              · exact List.mem_of_mem_getLast? (b.symm.trans h1)
              · exact List.mem_of_mem_head? (b.symm.trans h1)
            have hYY' : Y' = Y :=
              eq_of_mem_of_nodup_flatten hBok.2 hY'B hYB huin (List.mem_of_mem_head? huY)
            subst hYY'
            exact hYnone G[i] hXG hXlen hsame
          have hneJ : X ≠ G[j] := by
            intro hEq
            subst hEq
            have hvin : v ∈ Y' := by
              rcases hvXj with h1 | h1 <;> rcases hsame with ⟨a, b⟩ | ⟨a, b⟩
              · exact List.mem_of_mem_head? (a.symm.trans h1)
              · exact List.mem_of_mem_getLast? (a.symm.trans h1)
              · exact List.mem_of_mem_getLast? (b.symm.trans h1)
              · exact List.mem_of_mem_head? (b.symm.trans h1)
            have hYY' : Y' = Y :=
              eq_of_mem_of_nodup_flatten hBok.2 hY'B hYB hvin (List.mem_of_mem_getLast? hvY)
            subst hYY'
            exact hYnone G[j] hXG hXlen hsame
          exact ⟨X, hkeep X hXG hneI hneJ, hXlen, hsame⟩
        · refine ⟨Y, hYB, ?_, ?_⟩
          · simp only [decide_eq_true_eq]
            exact ⟨hYlen, fun ⟨X, hXG, hXlen, hsame⟩ => hYnone X hXG hXlen hsame⟩
          · simp only [decide_eq_false_iff_not]; exact fun ⟨_, hn⟩ => hn ⟨Z, hZG', hZlen, hZsame⟩
      obtain ⟨t, ht, G₁, hreach, hall₁⟩ :=
        ih (unmatchedCount G' B) hlt G' hG'ok hPerm' hSing' hEnd' rfl
      exact ⟨1 + t, by omega, G₁, reachIn_trans (reachIn_one htr) hreach, hall₁⟩

private theorem matched_symm {G B : Genome} (hGok : GenomeOk G)
    (hEnd : ∀ g, IsEndpoint G g ↔ IsEndpoint B g)
    (hmatch : ∀ Y ∈ B, 2 ≤ Y.length → ∃ X ∈ G, 2 ≤ X.length ∧ SameEndpoints X Y) :
    ∀ X ∈ G, 2 ≤ X.length → ∃ Y ∈ B, 2 ≤ Y.length ∧ SameEndpoints X Y := by
  intro X hXG hXlen
  obtain ⟨u, _, huX, _⟩ := exists_endpoints hXlen
  obtain ⟨Y, hYB, hYlen, huY⟩ := (hEnd u).mp ⟨X, hXG, hXlen, Or.inl huX⟩
  obtain ⟨X', hX'G, _, hsame⟩ := hmatch Y hYB hYlen
  have huX' : u ∈ X' := by
    rcases huY with h1 | h1 <;> rcases hsame with ⟨a, b⟩ | ⟨a, b⟩
    · exact List.mem_of_mem_head? (a.trans h1)
    · exact List.mem_of_mem_getLast? (b.trans h1)
    · exact List.mem_of_mem_getLast? (b.trans h1)
    · exact List.mem_of_mem_head? (a.trans h1)
  have hEq : X' = X := eq_of_mem_of_nodup_flatten hGok.2 hX'G hXG huX' (List.mem_of_mem_head? huX)
  subst hEq
  exact ⟨Y, hYB, hYlen, hsame⟩

private theorem phase2_internal (B : Genome) (hBok : GenomeOk B) :
    ∀ m (G : Genome),
      GenomeOk G → G.flatten.Perm B.flatten →
      (∀ g, IsSingleton G g ↔ IsSingleton B g) →
      (∀ g, IsEndpoint G g ↔ IsEndpoint B g) →
      (∀ Y ∈ B, 2 ≤ Y.length → ∃ X ∈ G, 2 ≤ X.length ∧ SameEndpoints X Y) →
      misplacedCount G B = m →
      ∃ t ≤ 2 * m, ∃ G₂ : Genome, ReachIn t G G₂ ∧
        (∀ Y ∈ B, 2 ≤ Y.length → ∃ X ∈ G₂, 2 ≤ X.length ∧ SameEndpoints X Y ∧ X.Perm Y) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro G hGok hPerm hSing hEnd hmatch hm
    classical
    by_cases hmis : ∃ g ∈ B.flatten, ∃ X ∈ G, ∃ Y ∈ B,
        2 ≤ X.length ∧ 2 ≤ Y.length ∧ SameEndpoints X Y ∧ g ∈ X ∧ g ∉ Y
    · obtain ⟨g, hgB, X, hXG, Y, hYB, hXlen, hYlen, hXY, hgX, hgnotY⟩ := hmis
      -- `g` is not an endpoint of `X` because both endpoints of `X` belong to `Y`
      have hgHead : X.head? ≠ some g := by
        intro h1
        apply hgnotY
        rcases hXY with ⟨a, _⟩ | ⟨a, _⟩
        · exact List.mem_of_mem_head? (a.symm.trans h1)
        · exact List.mem_of_mem_getLast? (a.symm.trans h1)
      have hgLast : X.getLast? ≠ some g := by
        intro h1
        apply hgnotY
        rcases hXY with ⟨_, b⟩ | ⟨_, b⟩
        · exact List.mem_of_mem_getLast? (b.symm.trans h1)
        · exact List.mem_of_mem_head? (b.symm.trans h1)
      obtain ⟨U, V, hU, hV, hXeq⟩ := split_internal hgX hgHead hgLast
      -- Find target chromosome `Y'` in `B` containing `g`
      obtain ⟨Y', hY'B, hgY'⟩ := List.mem_flatten.mp hgB
      have hY'len : 2 ≤ Y'.length := by
        have hne := hBok.1 Y' hY'B
        by_contra hlt
        have h1 : Y'.length = 1 := by
          have : 0 < Y'.length := List.length_pos_iff.mpr hne
          omega
        obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
        have ha : g = a := by simpa using hgY'
        subst ha
        have hsG : [g] ∈ G := (hSing g).mpr hY'B
        have hEq : [g] = X := eq_of_mem_of_nodup_flatten hGok.2 hsG hXG (by simp) hgX
        rw [← hEq] at hXlen
        simp at hXlen
      obtain ⟨X', hX'G, hX'len, hX'Y'⟩ := hmatch Y' hY'B hY'len
      obtain ⟨W₁, W₂, hW₁, hW₂, hX'eq⟩ := split_two_nonempty hX'len
      obtain ⟨i, hi, hGi⟩ := List.getElem_of_mem hXG
      obtain ⟨j, hj, hGj⟩ := List.getElem_of_mem hX'G
      have hij : (⟨i, hi⟩ : Fin G.length) ≠ ⟨j, hj⟩ := by
        intro heq
        have hij' : i = j := congrArg Fin.val heq
        subst hij'
        have hXX' : X = X' := hGi.symm.trans hGj
        subst hXX'
        obtain ⟨u, _, huX, _⟩ := exists_endpoints hXlen
        have huY : u ∈ Y := by
          rcases hXY with ⟨a, _⟩ | ⟨a, _⟩
          · exact List.mem_of_mem_head? (a.symm.trans huX)
          · exact List.mem_of_mem_getLast? (a.symm.trans huX)
        have huY' : u ∈ Y' := by
          rcases hX'Y' with ⟨a, _⟩ | ⟨a, _⟩
          · exact List.mem_of_mem_head? (a.symm.trans huX)
          · exact List.mem_of_mem_getLast? (a.symm.trans huX)
        have hYY' : Y = Y' := eq_of_mem_of_nodup_flatten hBok.2 hYB hY'B huY huY'
        subst hYY'
        exact hgnotY hgY'
      have hne : i ≠ j := fun h => hij (Fin.ext h)
      have hstep : ReachIn 2 G ((G.set i (U ++ V)).set j (W₁ ++ [g] ++ W₂)) :=
        reachIn_move_gene hij hU hV hW₁ hW₂ (hGi.trans hXeq) (hGj.trans hX'eq)
      let G' := (G.set i (U ++ V)).set j (W₁ ++ [g] ++ W₂)
      have hinv := reachIn_invariants hstep
      have hG'ok : GenomeOk G' :=
        ⟨hinv.2.2.1 hGok.1, (List.Perm.nodup_iff hinv.2.1).mpr hGok.2⟩
      have hPerm' : G'.flatten.Perm B.flatten := hinv.2.1.trans hPerm
      have hSing' : ∀ x, IsSingleton G' x ↔ IsSingleton B x :=
        fun x => (hinv.2.2.2.1 x).trans (hSing x)
      have hEnd' : ∀ x, IsEndpoint G' x ↔ IsEndpoint B x :=
        fun x => (hinv.2.2.2.2 x).trans (hEnd x)
      have hUVlen : 2 ≤ (U ++ V).length := by
        have h1 : 0 < U.length := List.length_pos_iff.mpr hU
        have h2 : 0 < V.length := List.length_pos_iff.mpr hV
        simp; omega
      have hWlen : 2 ≤ (W₁ ++ [g] ++ W₂).length := by
        have h1 : 0 < W₁.length := List.length_pos_iff.mpr hW₁
        have h2 : 0 < W₂.length := List.length_pos_iff.mpr hW₂
        simp; omega
      have hUVsame : SameEndpoints (U ++ V) X := by
        rw [hXeq]
        exact Or.inl ⟨by rw [List.head?_append_of_ne_nil _ hU, List.append_assoc,
            List.head?_append_of_ne_nil _ hU],
          by rw [List.getLast?_append_of_ne_nil _ hV, List.getLast?_append_of_ne_nil _ hV]⟩
      have hWsame : SameEndpoints (W₁ ++ [g] ++ W₂) X' := by
        rw [hX'eq]
        exact Or.inl ⟨by rw [List.append_assoc, List.head?_append_of_ne_nil _ hW₁,
            List.head?_append_of_ne_nil _ hW₁],
          by rw [List.getLast?_append_of_ne_nil _ hW₂, List.getLast?_append_of_ne_nil _ hW₂]⟩
      have hG'i : G'[i]'(by simp [G', hi]) = U ++ V := by
        simp only [G']
        rw [List.getElem_set_ne (Ne.symm hne), List.getElem_set_self]
      have hG'j : G'[j]'(by simp [G', hj]) = W₁ ++ [g] ++ W₂ := by
        simp only [G']
        rw [List.getElem_set_self]
      have hG'k (k : ℕ) (hk : k < G.length) (hki : k ≠ i) (hkj : k ≠ j) :
          G'[k]'(by simp [G', hk]) = G[k] := by
        simp only [G']
        rw [List.getElem_set_ne (Ne.symm hkj), List.getElem_set_ne (Ne.symm hki)]
      have hmatch' : ∀ Y₁ ∈ B, 2 ≤ Y₁.length → ∃ X₁ ∈ G', 2 ≤ X₁.length ∧ SameEndpoints X₁ Y₁ := by
        intro Y₁ hY₁ hY₁len
        obtain ⟨X₁, hX₁G, hX₁len, hsame⟩ := hmatch Y₁ hY₁ hY₁len
        obtain ⟨k, hk, hGk⟩ := List.getElem_of_mem hX₁G
        by_cases hki : k = i
        · subst hki
          have hEq : X₁ = X := hGk.symm.trans hGi
          subst hEq
          exact ⟨U ++ V, hG'i ▸ List.getElem_mem (by simp [G', hi]), hUVlen,
            sameEndpoints_trans hUVsame hsame⟩
        · by_cases hkj : k = j
          · subst hkj
            have hEq : X₁ = X' := hGk.symm.trans hGj
            subst hEq
            exact ⟨W₁ ++ [g] ++ W₂, hG'j ▸ List.getElem_mem (by simp [G', hj]), hWlen,
              sameEndpoints_trans hWsame hsame⟩
          · exact ⟨X₁, hGk ▸ (hG'k k hk hki hkj ▸ List.getElem_mem (by simp [G', hk])),
              hX₁len, hsame⟩
      have hlt : misplacedCount G' B < m := by
        rw [← hm]
        unfold misplacedCount
        apply filter_length_lt
        · intro x _ htrue
          simp only [decide_eq_true_eq] at htrue ⊢
          obtain ⟨X₁, hX₁G', Y₁, hY₁B, hX₁len, hY₁len, hsame, hxX₁, hxnotY₁⟩ := htrue
          obtain ⟨k, hk', hG'kEq⟩ := List.getElem_of_mem hX₁G'
          have hk : k < G.length := by simpa [G'] using hk'
          by_cases hki : k = i
          · subst hki
            have hEq : X₁ = U ++ V := hG'kEq.symm.trans hG'i
            subst hEq
            have hxX : x ∈ X := by
              rw [hXeq]
              simp only [List.mem_append] at hxX₁ ⊢
              rcases hxX₁ with h | h <;> simp [h]
            exact ⟨X, hXG, Y₁, hY₁B, hXlen, hY₁len,
              sameEndpoints_trans (sameEndpoints_symm hUVsame) hsame, hxX, hxnotY₁⟩
          · by_cases hkj : k = j
            · subst hkj
              have hEq : X₁ = W₁ ++ [g] ++ W₂ := hG'kEq.symm.trans hG'j
              subst hEq
              have hY₁eq : Y₁ = Y' := by
                obtain ⟨u, _, huW, _⟩ := exists_endpoints hWlen
                have huX' : X'.head? = some u ∨ X'.getLast? = some u := by
                  rcases hWsame with ⟨a, _⟩ | ⟨a, _⟩
                  · exact Or.inl (a.symm.trans huW)
                  · exact Or.inr (a.symm.trans huW)
                have huY₁ : u ∈ Y₁ := by
                  rcases hsame with ⟨a, _⟩ | ⟨a, _⟩
                  · exact List.mem_of_mem_head? (a.symm.trans huW)
                  · exact List.mem_of_mem_getLast? (a.symm.trans huW)
                have huY' : u ∈ Y' := by
                  rcases huX' with h1 | h1 <;> rcases hX'Y' with ⟨a, b⟩ | ⟨a, b⟩
                  · exact List.mem_of_mem_head? (a.symm.trans h1)
                  · exact List.mem_of_mem_getLast? (a.symm.trans h1)
                  · exact List.mem_of_mem_getLast? (b.symm.trans h1)
                  · exact List.mem_of_mem_head? (b.symm.trans h1)
                exact eq_of_mem_of_nodup_flatten hBok.2 hY₁B hY'B huY₁ huY'
              subst Y₁
              have hne_g : x ≠ g := fun h => hxnotY₁ (h ▸ hgY')
              have hxX' : x ∈ X' := by
                rw [hX'eq]
                simp only [List.mem_append, List.mem_singleton] at hxX₁ ⊢
                rcases hxX₁ with (h | h) | h
                · exact Or.inl h
                · exact absurd h hne_g
                · exact Or.inr h
              exact ⟨X', hX'G, Y', hY'B, hX'len, hY'len, hX'Y', hxX', hxnotY₁⟩
            · have hEq : X₁ = G[k] := hG'kEq.symm.trans (hG'k k hk hki hkj)
              subst hEq
              exact ⟨G[k], List.getElem_mem hk, Y₁, hY₁B, hX₁len, hY₁len, hsame, hxX₁, hxnotY₁⟩
        · refine ⟨g, hgB, ?_, ?_⟩
          · simp only [decide_eq_true_eq]
            exact ⟨X, hXG, Y, hYB, hXlen, hYlen, hXY, hgX, hgnotY⟩
          · simp only [decide_eq_false_iff_not]
            rintro ⟨X₁, hX₁G', Y₁, hY₁B, _, _, hsame, hgX₁, hgnotY₁⟩
            have hgW : g ∈ W₁ ++ [g] ++ W₂ := by simp
            have hWmem : W₁ ++ [g] ++ W₂ ∈ G' := hG'j ▸ List.getElem_mem (by simp [G', hj])
            have hX₁eq : X₁ = W₁ ++ [g] ++ W₂ :=
              eq_of_mem_of_nodup_flatten hG'ok.2 hX₁G' hWmem hgX₁ hgW
            subst hX₁eq
            obtain ⟨u, _, huW, _⟩ := exists_endpoints hWlen
            have huX' : X'.head? = some u ∨ X'.getLast? = some u := by
              rcases hWsame with ⟨a, _⟩ | ⟨a, _⟩
              · exact Or.inl (a.symm.trans huW)
              · exact Or.inr (a.symm.trans huW)
            have huY₁ : u ∈ Y₁ := by
              rcases hsame with ⟨a, _⟩ | ⟨a, _⟩
              · exact List.mem_of_mem_head? (a.symm.trans huW)
              · exact List.mem_of_mem_getLast? (a.symm.trans huW)
            have huY' : u ∈ Y' := by
              rcases huX' with h1 | h1 <;> rcases hX'Y' with ⟨a, b⟩ | ⟨a, b⟩
              · exact List.mem_of_mem_head? (a.symm.trans h1)
              · exact List.mem_of_mem_getLast? (a.symm.trans h1)
              · exact List.mem_of_mem_getLast? (b.symm.trans h1)
              · exact List.mem_of_mem_head? (b.symm.trans h1)
            have hY₁eq : Y₁ = Y' := eq_of_mem_of_nodup_flatten hBok.2 hY₁B hY'B huY₁ huY'
            subst hY₁eq
            exact hgnotY₁ hgY'
      obtain ⟨t, ht, G₂, hreach, hall₂⟩ :=
        ih (misplacedCount G' B) hlt G' hG'ok hPerm' hSing' hEnd' hmatch' rfl
      exact ⟨2 + t, by omega, G₂, reachIn_trans hstep hreach, hall₂⟩
    · -- No misplaced gene: every matched pair `X, Y` has the same gene set, hence `X.Perm Y`
      refine ⟨0, Nat.zero_le _, G, reachIn_refl G, fun Y hYB hYlen => ?_⟩
      obtain ⟨X, hXG, hXlen, hXY⟩ := hmatch Y hYB hYlen
      refine ⟨X, hXG, hXlen, hXY, ?_⟩
      have hndX := (List.nodup_flatten.mp hGok.2).1 _ hXG
      have hndY := (List.nodup_flatten.mp hBok.2).1 _ hYB
      refine (List.perm_ext_iff_of_nodup hndX hndY).mpr fun g => ⟨fun hgX => ?_, fun hgY => ?_⟩
      · by_contra hgnotY
        have hgB : g ∈ B.flatten := hPerm.subset (List.mem_flatten.mpr ⟨X, hXG, hgX⟩)
        exact hmis ⟨g, hgB, X, hXG, Y, hYB, hXlen, hYlen, hXY, hgX, hgnotY⟩
      · have hgG : g ∈ G.flatten := hPerm.symm.subset (List.mem_flatten.mpr ⟨Y, hYB, hgY⟩)
        obtain ⟨X', hX'G, hgX'⟩ := List.mem_flatten.mp hgG
        have hX'len : 2 ≤ X'.length := by
          have hne := hGok.1 X' hX'G
          by_contra hlt
          have h1 : X'.length = 1 := by
            have : 0 < X'.length := List.length_pos_iff.mpr hne
            omega
          obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
          have ha : g = a := by simpa using hgX'
          subst ha
          have hsB : [g] ∈ B := (hSing g).mp hX'G
          have hEq : [g] = Y := eq_of_mem_of_nodup_flatten hBok.2 hsB hYB (by simp) hgY
          rw [← hEq] at hYlen
          simp at hYlen
        obtain ⟨Y', hY'B, hY'len, hX'Y'⟩ := matched_symm hGok hEnd hmatch X' hX'G hX'len
        have hgY' : g ∈ Y' := by
          by_contra hgnotY'
          exact hmis ⟨g, List.mem_flatten.mpr ⟨Y, hYB, hgY⟩, X', hX'G, Y', hY'B,
            hX'len, hY'len, hX'Y', hgX', hgnotY'⟩
        have hYY' : Y' = Y := eq_of_mem_of_nodup_flatten hBok.2 hY'B hYB hgY' hgY
        subst hYY'
        obtain ⟨u, _, huY, _⟩ := exists_endpoints hYlen
        have huX : u ∈ X := by
          rcases hXY with ⟨a, _⟩ | ⟨_, b⟩
          · exact List.mem_of_mem_head? (a.trans huY)
          · exact List.mem_of_mem_getLast? (b.trans huY)
        have huX' : u ∈ X' := by
          rcases hX'Y' with ⟨a, _⟩ | ⟨_, b⟩
          · exact List.mem_of_mem_head? (a.trans huY)
          · exact List.mem_of_mem_getLast? (b.trans huY)
        have hXX' : X' = X := eq_of_mem_of_nodup_flatten hGok.2 hX'G hXG huX' huX
        exact hXX' ▸ hgX'

private theorem reachIn_sort_chrom_aux :
    ∀ (S : List ℕ) (G : Genome) (i j : Fin G.length), i ≠ j → 2 ≤ G[j.1].length →
      ∀ (P R : List ℕ), P ≠ [] → G[i.1] = P ++ R → R.Nodup → R.Perm S →
        R.getLast? = S.getLast? →
        ∃ t ≤ 4 * S.length, ReachIn t G (G.set i.1 (P ++ S)) := by
  intro S
  induction S with
  | nil =>
    intro G i j _ _ P R _ hGi _ hPerm _
    have hR : R = [] := hPerm.symm.nil_eq.symm
    subst hR
    exact ⟨0, by simp, by rw [← hGi, List.set_getElem_self]; exact reachIn_refl G⟩
  | cons g S ih =>
    intro G i j hij hj P R hP hGi hndR hPerm hlast
    cases S with
    | nil =>
      have hR : R = [g] := List.Perm.eq_singleton hPerm
      subst hR
      exact ⟨0, by simp, by rw [← hGi, List.set_getElem_self]; exact reachIn_refl G⟩
    | cons s₁ S' =>
      have hndS : (g :: s₁ :: S').Nodup := (List.Perm.nodup_iff hPerm).mp hndR
      have hgR : g ∈ R := hPerm.symm.subset (by simp)
      have hlastS : (g :: s₁ :: S').getLast? = (s₁ :: S').getLast? := by simp
      have hgNotLast : R.getLast? ≠ some g := by
        intro hEq
        rw [hlast, hlastS] at hEq
        exact (List.nodup_cons.mp hndS).1 (List.mem_of_mem_getLast? hEq)
      obtain ⟨U, V, rfl⟩ := List.append_of_mem hgR
      have hV : V ≠ [] := by
        rintro rfl
        exact hgNotLast (by simp)
      have hlastUV : (U ++ V).getLast? = (s₁ :: S').getLast? := by
        rw [List.getLast?_append_of_ne_nil _ hV, ← hlastS, ← hlast]
        have : U ++ g :: V = (U ++ [g]) ++ V := by simp
        rw [this, List.getLast?_append_of_ne_nil _ hV]
      have hPermUV : (U ++ V).Perm (s₁ :: S') := by
        have h1 : (g :: (U ++ V)).Perm (U ++ g :: V) := List.perm_middle.symm
        exact (List.perm_cons g).mp (h1.trans hPerm)
      have hndUV : (U ++ V).Nodup := by
        have h1 : (g :: (U ++ V)).Nodup :=
          (List.Perm.nodup_iff List.perm_middle.symm).mpr hndR
        exact (List.nodup_cons.mp h1).2
      have hstep : ReachIn 4 G (G.set i.1 (P ++ [g] ++ U ++ V)) :=
        reachIn_reposition_gene hij hP hV (by simpa [List.append_assoc] using hGi) hj
      let G₁ := G.set i.1 (P ++ [g] ++ U ++ V)
      have hlen1 : G₁.length = G.length := by simp [G₁]
      let i₁ : Fin G₁.length := ⟨i.1, by rw [hlen1]; exact i.2⟩
      let j₁ : Fin G₁.length := ⟨j.1, by rw [hlen1]; exact j.2⟩
      have hij1 : i₁ ≠ j₁ := fun h => hij (Fin.ext (congrArg (fun k : Fin G₁.length => k.1) h))
      have hj1 : 2 ≤ G₁[j₁.1].length := by
        have hne : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
        simpa [G₁, j₁, List.getElem_set_ne hne.symm] using hj
      have hG1i : G₁[i₁.1] = (P ++ [g]) ++ (U ++ V) := by
        simp only [G₁, i₁, List.append_assoc]
        rw [List.getElem_set_self]
      obtain ⟨t, ht, hreach⟩ :=
        ih G₁ i₁ j₁ hij1 hj1 (P ++ [g]) (U ++ V) (by simp) hG1i hndUV hPermUV hlastUV
      have heq : G₁.set i₁.1 ((P ++ [g]) ++ s₁ :: S') = G.set i.1 (P ++ g :: s₁ :: S') := by
        simp [G₁, i₁, List.set_set, List.append_assoc]
      rw [heq] at hreach
      exact ⟨4 + t, by simp at ht ⊢; omega, reachIn_trans hstep hreach⟩

private theorem reachIn_sort_chrom {G : Genome} {i j : Fin G.length} (hij : i ≠ j)
    (hj : 2 ≤ G[j.1].length) {T : List ℕ} (hnd : G[i.1].Nodup) (hPerm : G[i.1].Perm T)
    (hhead : G[i.1].head? = T.head?) (hlast : G[i.1].getLast? = T.getLast?) :
    ∃ t ≤ 4 * G[i.1].length, ReachIn t G (G.set i.1 T) := by
  cases hXi : G[i.1] with
  | nil =>
    rw [hXi] at hPerm
    have hT : T = [] := hPerm.nil_eq.symm
    subst hT
    exact ⟨0, by simp, by rw [← hXi, List.set_getElem_self]; exact reachIn_refl G⟩
  | cons a R =>
    rw [hXi] at hhead hlast hnd hPerm
    cases T with
    | nil => exact absurd hhead (by simp)
    | cons b S =>
      have hab : a = b := Option.some.inj (by simpa using hhead)
      subst hab
      have hPermRS : R.Perm S := (List.perm_cons a).mp hPerm
      have hndR : R.Nodup := (List.nodup_cons.mp hnd).2
      have hlastRS : R.getLast? = S.getLast? := by
        cases R with
        | nil =>
          have hS : S = [] := hPermRS.nil_eq.symm
          subst hS; rfl
        | cons r₁ R' =>
          cases S with
          | nil => exact absurd hPermRS.symm.nil_eq (by simp)
          | cons s₁ S' => simpa using hlast
      obtain ⟨t, ht, hreach⟩ :=
        reachIn_sort_chrom_aux S G i j hij hj [a] R (by simp) hXi hndR hPermRS hlastRS
      have hlen : S.length ≤ (a :: R).length := by
        rw [← hPermRS.length_eq]; simp
      exact ⟨t, by omega, by simpa using hreach⟩

private theorem phase3_sort (B : Genome) (hBok : GenomeOk B) :
    ∀ d k (G : Genome) (hk : k + d = G.length),
      GenomeOk G → G.flatten.Perm B.flatten →
      (∀ g, IsSingleton G g ↔ IsSingleton B g) →
      (∀ g, IsEndpoint G g ↔ IsEndpoint B g) →
      (∀ Y ∈ B, 2 ≤ Y.length → ∃ X ∈ G, 2 ≤ X.length ∧ SameEndpoints X Y ∧ X.Perm Y) →
      (∃ i j : Fin G.length, i ≠ j ∧ 2 ≤ G[i.1].length ∧ 2 ≤ G[j.1].length) →
      (∀ idx (hidx : idx < k), ∃ Y ∈ B, ChromosomeIdentical (G[idx]'(by omega)) Y) →
      ∃ t ≤ 4 * (G.drop k).flatten.length, ∃ G₃ : Genome, ReachIn t G G₃ ∧
        GenomeIdentical G₃ B := by
  intro d
  induction d with
  | zero =>
    intro k G hk hGok _ hSing _ hmatch _ hdone
    have hk' : k = G.length := by omega
    subst hk'
    refine ⟨0, by simp, G, reachIn_refl G, ?_, ?_⟩
    · intro X hXG
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hXG
      exact hdone idx hidx
    · intro Y hYB
      by_cases hYlen : 2 ≤ Y.length
      · obtain ⟨X, hXG, _, hXY, _⟩ := hmatch Y hYB hYlen
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hXG
        obtain ⟨Y', hY'B, hci⟩ := hdone idx hidx
        obtain ⟨u, _, huX, _⟩ := exists_endpoints (by
          have := hXY; cases hX : G[idx] with
          | nil => exact absurd (hGok.1 _ (List.getElem_mem hidx)) (by simp [hX])
          | cons a t =>
            have hperm := (hmatch Y hYB hYlen)
            have : G[idx].length = Y.length := by
              obtain ⟨X', hX'G, hX'len, hX'Y, hX'p⟩ := hmatch Y hYB hYlen
              obtain ⟨v, _, hvY, _⟩ := exists_endpoints hYlen
              have hv1 : v ∈ G[idx] := by
                rcases hXY with ⟨a, _⟩ | ⟨_, b⟩
                · exact List.mem_of_mem_head? (a.trans hvY)
                · exact List.mem_of_mem_getLast? (b.trans hvY)
              have hv2 : v ∈ X' := by
                rcases hX'Y with ⟨a, _⟩ | ⟨_, b⟩
                · exact List.mem_of_mem_head? (a.trans hvY)
                · exact List.mem_of_mem_getLast? (b.trans hvY)
              have hEq : G[idx] = X' :=
                eq_of_mem_of_nodup_flatten hGok.2 (List.getElem_mem hidx) hX'G hv1 hv2
              rw [hEq]; exact hX'p.length_eq
            omega)
        have huY : u ∈ Y := by
          rcases hXY with ⟨a, _⟩ | ⟨a, _⟩
          · exact List.mem_of_mem_head? (a.symm.trans huX)
          · exact List.mem_of_mem_getLast? (a.symm.trans huX)
        have huY' : u ∈ Y' := by
          rcases hci with h1 | h1
          · exact h1 ▸ List.mem_of_mem_head? huX
          · exact List.mem_reverse.mp (h1 ▸ List.mem_of_mem_head? huX)
        have hEq : Y' = Y := eq_of_mem_of_nodup_flatten hBok.2 hY'B hYB huY' huY
        exact ⟨G[idx], List.getElem_mem hidx, hEq ▸ hci⟩
      · have hne := hBok.1 Y hYB
        have h1 : Y.length = 1 := by
          have : 0 < Y.length := List.length_pos_iff.mpr hne
          omega
        obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
        exact ⟨[a], (hSing a).mpr hYB, Or.inl rfl⟩
  | succ d ih =>
    intro k G hk hGok hPerm hSing hEnd hmatch htwo hdone
    have hklt : k < G.length := by omega
    have hdrop : (G.drop k).flatten.length = G[k].length + (G.drop (k + 1)).flatten.length := by
      rw [List.drop_eq_getElem_cons hklt, List.flatten_cons, List.length_append]
    by_cases hlen : 2 ≤ G[k].length
    · have hmatchSym := matched_symm hGok hEnd (fun Y hY hYl => by
        obtain ⟨X, hXG, hXl, hXY, _⟩ := hmatch Y hY hYl
        exact ⟨X, hXG, hXl, hXY⟩)
      obtain ⟨Y, hYB, hYlen, hXY⟩ := hmatchSym G[k] (List.getElem_mem hklt) hlen
      obtain ⟨X', hX'G, _, hX'Y, hX'perm⟩ := hmatch Y hYB hYlen
      have hXeq : G[k] = X' := by
        obtain ⟨u, _, huY, _⟩ := exists_endpoints hYlen
        have hu1 : u ∈ G[k] := by
          rcases hXY with ⟨a, _⟩ | ⟨_, b⟩
          · exact List.mem_of_mem_head? (a.trans huY)
          · exact List.mem_of_mem_getLast? (b.trans huY)
        have hu2 : u ∈ X' := by
          rcases hX'Y with ⟨a, _⟩ | ⟨_, b⟩
          · exact List.mem_of_mem_head? (a.trans huY)
          · exact List.mem_of_mem_getLast? (b.trans huY)
        exact eq_of_mem_of_nodup_flatten hGok.2 (List.getElem_mem hklt) hX'G hu1 hu2
      have hPermY : G[k].Perm Y := hXeq ▸ hX'perm
      let T : List ℕ := if G[k].head? = Y.head? then Y else Y.reverse
      have hTci : ChromosomeIdentical T Y := by
        by_cases h : G[k].head? = Y.head? <;> simp [T, h, ChromosomeIdentical]
      have hTperm : G[k].Perm T := by
        by_cases h : G[k].head? = Y.head?
        · simpa [T, h] using hPermY
        · simpa [T, h] using hPermY.trans (List.reverse_perm Y).symm
      have hThead : G[k].head? = T.head? := by
        by_cases h : G[k].head? = Y.head?
        · simp [T, h]
        · rcases hXY with ⟨a, _⟩ | ⟨a, _⟩
          · exact absurd a h
          · simp only [T, h, ↓reduceIte, List.head?_reverse]
            exact a
      have hTlast : G[k].getLast? = T.getLast? := by
        by_cases h : G[k].head? = Y.head?
        · rcases hXY with ⟨_, b⟩ | ⟨a, b⟩
          · simp [T, h, b]
          · have hndY := (List.nodup_flatten.mp hBok.2).1 _ hYB
            exact absurd (h.symm.trans a) (head?_ne_getLast? hndY hYlen)
        · rcases hXY with ⟨a, _⟩ | ⟨_, b⟩
          · exact absurd a h
          · simp only [T, h, ↓reduceIte, List.getLast?_reverse]
            exact b
      obtain ⟨j, hjne, hjlen⟩ : ∃ j : Fin G.length, (⟨k, hklt⟩ : Fin G.length) ≠ j ∧
          2 ≤ G[j.1].length := by
        obtain ⟨a, b, hab, ha, hb⟩ := htwo
        by_cases hka : (⟨k, hklt⟩ : Fin G.length) = a
        · exact ⟨b, hka ▸ hab, hb⟩
        · exact ⟨a, hka, ha⟩
      obtain ⟨t₁, ht₁, hreach₁⟩ := reachIn_sort_chrom hjne hjlen
        ((List.nodup_flatten.mp hGok.2).1 _ (List.getElem_mem hklt)) hTperm hThead hTlast
      let G₁ := G.set k T
      have hinv₁ := reachIn_invariants hreach₁
      have hG₁ok : GenomeOk G₁ :=
        ⟨hinv₁.2.2.1 hGok.1, (List.Perm.nodup_iff hinv₁.2.1).mpr hGok.2⟩
      have hPerm₁ : G₁.flatten.Perm B.flatten := hinv₁.2.1.trans hPerm
      have hSing₁ : ∀ g, IsSingleton G₁ g ↔ IsSingleton B g :=
        fun g => (hinv₁.2.2.2.1 g).trans (hSing g)
      have hEnd₁ : ∀ g, IsEndpoint G₁ g ↔ IsEndpoint B g :=
        fun g => (hinv₁.2.2.2.2 g).trans (hEnd g)
      have hTlen : 2 ≤ T.length := by rw [← hTperm.length_eq]; exact hlen
      have hmatch₁ : ∀ Y₁ ∈ B, 2 ≤ Y₁.length →
          ∃ X₁ ∈ G₁, 2 ≤ X₁.length ∧ SameEndpoints X₁ Y₁ ∧ X₁.Perm Y₁ := by
        intro Y₁ hY₁ hY₁len
        obtain ⟨X₁, hX₁G, hX₁len, hsame, hX₁perm⟩ := hmatch Y₁ hY₁ hY₁len
        obtain ⟨idx, hidx, hGidx⟩ := List.getElem_of_mem hX₁G
        by_cases hik : idx = k
        · subst idx
          have hEq : X₁ = G[k] := hGidx.symm
          subst hEq
          have hTsame : SameEndpoints T G[k] := Or.inl ⟨hThead.symm, hTlast.symm⟩
          refine ⟨T, ?_, hTlen, sameEndpoints_trans hTsame hsame, hTperm.symm.trans hX₁perm⟩
          have hget : G₁[k]'(by simp [G₁, hklt]) = T := List.getElem_set_self _
          have hmem := List.getElem_mem (show k < G₁.length by simp [G₁, hklt])
          rwa [hget] at hmem
        · refine ⟨X₁, ?_, hX₁len, hsame, hX₁perm⟩
          have hget : G₁[idx]'(by simp [G₁, hidx]) = X₁ := by
            simp only [G₁]
            rw [List.getElem_set_ne (Ne.symm hik), hGidx]
          have hmem := List.getElem_mem (show idx < G₁.length by simp [G₁, hidx])
          rwa [hget] at hmem
      have htwo₁ : ∃ a b : Fin G₁.length, a ≠ b ∧ 2 ≤ G₁[a.1].length ∧ 2 ≤ G₁[b.1].length := by
        have hne : k ≠ j.1 := fun h => hjne (Fin.ext h)
        refine ⟨⟨k, by simp [G₁, hklt]⟩, ⟨j.1, by simp [G₁, j.2]⟩,
          fun h => hne (congrArg Fin.val h), ?_, ?_⟩
        · simpa [G₁] using hTlen
        · simpa [G₁, List.getElem_set_ne hne] using hjlen
      have hdone₁ : ∀ idx (hidx : idx < k + 1),
          ∃ Y₁ ∈ B, ChromosomeIdentical (G₁[idx]'(by simp [G₁]; omega)) Y₁ := by
        intro idx hidx
        by_cases hik : idx = k
        · subst idx
          exact ⟨Y, hYB, by simpa [G₁] using hTci⟩
        · have hlt : idx < k := by omega
          simpa [G₁, List.getElem_set_ne (Ne.symm hik)] using hdone idx hlt
      obtain ⟨t₂, ht₂, G₃, hreach₂, hid⟩ :=
        ih (k + 1) G₁ (by simp [G₁]; omega) hG₁ok hPerm₁ hSing₁ hEnd₁ hmatch₁ htwo₁ hdone₁
      have hdrop₁ : G₁.drop (k + 1) = G.drop (k + 1) := by
        apply List.ext_getElem (by simp [G₁])
        intro m hm1 hm2
        simp only [List.getElem_drop, G₁]
        rw [List.getElem_set_ne (by omega)]
      rw [hdrop₁] at ht₂
      dsimp only at ht₁
      exact ⟨t₁ + t₂, by rw [hdrop]; omega, G₃, reachIn_trans hreach₁ hreach₂, hid⟩
    · -- `G[k]` is a singleton, hence already identical to a chromosome of `B`
      have hne := hGok.1 G[k] (List.getElem_mem hklt)
      have h1 : G[k].length = 1 := by
        have : 0 < G[k].length := List.length_pos_iff.mpr hne
        omega
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1
      have haG : IsSingleton G a := by
        change [a] ∈ G
        rw [← ha]
        exact List.getElem_mem hklt
      have haB : [a] ∈ B := (hSing a).mp haG
      have hdone₁ : ∀ idx (hidx : idx < k + 1),
          ∃ Y₁ ∈ B, ChromosomeIdentical (G[idx]'(by omega)) Y₁ := by
        intro idx hidx
        by_cases hik : idx = k
        · subst idx
          exact ⟨[a], haB, Or.inl ha⟩
        · exact hdone idx (by omega)
      obtain ⟨t₂, ht₂, G₃, hreach₂, hid⟩ :=
        ih (k + 1) G (by omega) hGok hPerm hSing hEnd hmatch htwo hdone₁
      exact ⟨t₂, by rw [hdrop]; omega, G₃, hreach₂, hid⟩

/-- **Short translocation sequence.** Any feasible well-formed instance `(A, B, K)` over `n` genes
has a translocation sequence of length at most `min K (7 * n)`. -/
private theorem feasible_short {A B : Genome} {K : ℕ}
    (hwf : WellFormed (A, B, K)) (hfeas : UnsignedTranslocationDistanceFeasible (A, B, K)) :
    ∃ t ≤ K, t ≤ 7 * A.flatten.length ∧
      ∃ G : ℕ → Genome, G 0 = A ∧ (∀ s < t, Translocation (G s) (G (s + 1))) ∧
        GenomeIdentical (G t) B := by
  classical
  obtain ⟨t₀, ht₀K, G₀, hG₀0, hG₀step, hG₀id⟩ := hfeas
  dsimp only at ht₀K hG₀0 hG₀id
  by_cases hshort : t₀ ≤ 7 * A.flatten.length
  · exact ⟨t₀, ht₀K, hshort, G₀, hG₀0, hG₀step, hG₀id⟩
  · have ht₀pos : 0 < t₀ := by omega
    have hAok : GenomeOk A :=
      ⟨fun X hX => (hwf.1 X (List.mem_append_left _ hX)).1, hwf.2.1⟩
    have hBok : GenomeOk B :=
      ⟨fun X hX => (hwf.1 X (List.mem_append_right _ hX)).1,
        (List.Perm.nodup_iff hwf.2.2).mp hwf.2.1⟩
    have hreach₀ : ReachIn t₀ A (G₀ t₀) := ⟨G₀, hG₀0, hG₀step, rfl⟩
    have hinv₀ := reachIn_invariants hreach₀
    have hid₀ := genomeIdentical_invariants hG₀id
    have hSing : ∀ g, IsSingleton A g ↔ IsSingleton B g :=
      fun g => (hinv₀.2.2.2.1 g).symm.trans (hid₀.1 g)
    have hEnd : ∀ g, IsEndpoint A g ↔ IsEndpoint B g :=
      fun g => (hinv₀.2.2.2.2 g).symm.trans (hid₀.2 g)
    have hfirst := translocation_invariants (hG₀0 ▸ hG₀step 0 ht₀pos)
    have htwoA : ∃ i j : Fin A.length, i ≠ j ∧ 2 ≤ A[i.1].length ∧ 2 ≤ A[j.1].length :=
      hfirst.2.2.2.2.2.1
    -- Phase 1: pair endpoints (≤ |B| ≤ n steps)
    obtain ⟨t₁, ht₁, G₁, hreach₁, hmatch₁⟩ :=
      phase1_endpoints B hBok (unmatchedCount A B) A hAok hwf.2.2 hSing hEnd rfl
    have ht₁le : t₁ ≤ A.flatten.length := by
      have hfl : unmatchedCount A B ≤ B.length := List.length_filter_le _ _
      have hBl : B.length ≤ B.flatten.length := length_le_flatten_length hBok.1
      have hABlen : A.flatten.length = B.flatten.length := hwf.2.2.length_eq
      omega
    have hinv₁ := reachIn_invariants hreach₁
    have hG₁ok : GenomeOk G₁ :=
      ⟨hinv₁.2.2.1 hAok.1, (List.Perm.nodup_iff hinv₁.2.1).mpr hAok.2⟩
    have hPerm₁ : G₁.flatten.Perm B.flatten := hinv₁.2.1.trans hwf.2.2
    have hSing₁ : ∀ g, IsSingleton G₁ g ↔ IsSingleton B g :=
      fun g => (hinv₁.2.2.2.1 g).trans (hSing g)
    have hEnd₁ : ∀ g, IsEndpoint G₁ g ↔ IsEndpoint B g :=
      fun g => (hinv₁.2.2.2.2 g).trans (hEnd g)
    -- Phase 2: move internal genes to target chromosomes (≤ 2 * n steps)
    obtain ⟨t₂, ht₂, G₂, hreach₂, hmatch₂⟩ :=
      phase2_internal B hBok (misplacedCount G₁ B) G₁ hG₁ok hPerm₁ hSing₁ hEnd₁ hmatch₁ rfl
    have ht₂le : t₂ ≤ 2 * A.flatten.length := by
      have hfl : misplacedCount G₁ B ≤ B.flatten.length := List.length_filter_le _ _
      have hABlen : A.flatten.length = B.flatten.length := hwf.2.2.length_eq
      omega
    have hinv₂ := reachIn_invariants hreach₂
    have hG₂ok : GenomeOk G₂ :=
      ⟨hinv₂.2.2.1 hG₁ok.1, (List.Perm.nodup_iff hinv₂.2.1).mpr hG₁ok.2⟩
    have hPerm₂ : G₂.flatten.Perm B.flatten := hinv₂.2.1.trans hPerm₁
    have hSing₂ : ∀ g, IsSingleton G₂ g ↔ IsSingleton B g :=
      fun g => (hinv₂.2.2.2.1 g).trans (hSing₁ g)
    have hEnd₂ : ∀ g, IsEndpoint G₂ g ↔ IsEndpoint B g :=
      fun g => (hinv₂.2.2.2.2 g).trans (hEnd₁ g)
    have htwo₂ : ∃ i j : Fin G₂.length, i ≠ j ∧ 2 ≤ G₂[i.1].length ∧ 2 ≤ G₂[j.1].length := by
      obtain ⟨a, b, hab, ha, hb⟩ := htwoA
      obtain ⟨u, _, hu, _⟩ := exists_endpoints ha
      obtain ⟨v, _, hv, _⟩ := exists_endpoints hb
      have hu2 : IsEndpoint G₂ u := (hEnd₂ u).mpr ((hEnd u).mp
        ⟨A[a.1], List.getElem_mem a.2, ha, Or.inl hu⟩)
      have hv2 : IsEndpoint G₂ v := (hEnd₂ v).mpr ((hEnd v).mp
        ⟨A[b.1], List.getElem_mem b.2, hb, Or.inl hv⟩)
      obtain ⟨X₁, hX₁, hX₁l, huX₁⟩ := hu2
      obtain ⟨X₂, hX₂, hX₂l, hvX₂⟩ := hv2
      obtain ⟨i₁, hi₁, hGi₁⟩ := List.getElem_of_mem hX₁
      obtain ⟨j₁, hj₁, hGj₁⟩ := List.getElem_of_mem hX₂
      by_cases hij : i₁ = j₁
      · subst hij
        -- Both `u` and `v` are endpoints of `G₂[i₁]`; pick another endpoint of `A[a.1]` or `A[b.1]`
        obtain ⟨u', hu'eq, hu'ne⟩ : ∃ u', A[a.1].getLast? = some u' ∧ u' ≠ u := by
          obtain ⟨u₁, u₂, h1, h2⟩ := exists_endpoints ha
          have hu1 : u₁ = u := Option.some.inj (h1.symm.trans hu)
          subst hu1
          refine ⟨u₂, h2, fun h => ?_⟩
          subst h
          exact head?_ne_getLast? ((List.nodup_flatten.mp hAok.2).1 _ (List.getElem_mem a.2)) ha
            (h1.trans h2.symm)
        obtain ⟨X₃, hX₃, hX₃l, hu'X₃⟩ := (hEnd₂ u').mpr ((hEnd u').mp
          ⟨A[a.1], List.getElem_mem a.2, ha, Or.inr hu'eq⟩)
        obtain ⟨k₁, hk₁, hGk₁⟩ := List.getElem_of_mem hX₃
        have hik : i₁ ≠ k₁ := by
          intro heq
          subst heq
          have hX13 : X₁ = X₃ := hGi₁.symm.trans hGk₁
          have hX12 : X₁ = X₂ := hGi₁.symm.trans hGj₁
          subst hX13 hX12
          have hvne : v ≠ u := fun h => hab (idx_eq_of_mem_of_nodup_flatten hAok.2
            (h ▸ List.mem_of_mem_head? hu) (List.mem_of_mem_head? hv))
          have hvu' : v ≠ u' := fun h => hab (idx_eq_of_mem_of_nodup_flatten hAok.2
            (h ▸ List.mem_of_mem_getLast? hu'eq) (List.mem_of_mem_head? hv))
          rcases huX₁ with h1 | h1 <;> rcases hvX₂ with h2 | h2 <;> rcases hu'X₃ with h3 | h3
          · exact hvne (Option.some.inj (h2.symm.trans h1))
          · exact hvne (Option.some.inj (h2.symm.trans h1))
          · exact hu'ne (Option.some.inj (h3.symm.trans h1))
          · exact hvu' (Option.some.inj (h2.symm.trans h3))
          · exact hvu' (Option.some.inj (h2.symm.trans h3))
          · exact hu'ne (Option.some.inj (h3.symm.trans h1))
          · exact hvne (Option.some.inj (h2.symm.trans h1))
          · exact hvne (Option.some.inj (h2.symm.trans h1))
        exact ⟨⟨i₁, hi₁⟩, ⟨k₁, hk₁⟩, fun h => hik (congrArg Fin.val h),
          hGi₁ ▸ hX₁l, hGk₁ ▸ hX₃l⟩
      · exact ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩, fun h => hij (congrArg Fin.val h),
          hGi₁ ▸ hX₁l, hGj₁ ▸ hX₂l⟩
    -- Phase 3: sort internal genes within each chromosome (≤ 4 * n steps)
    obtain ⟨t₃, ht₃, G₃, hreach₃, hid₃⟩ :=
      phase3_sort B hBok G₂.length 0 G₂ (by simp) hG₂ok hPerm₂ hSing₂ hEnd₂ hmatch₂ htwo₂
        (fun _ h => absurd h (Nat.not_lt_zero _))
    have ht₃le : t₃ ≤ 4 * A.flatten.length := by
      have hlen : G₂.flatten.length = A.flatten.length :=
        (hinv₂.2.1.trans hinv₁.2.1).length_eq
      simpa [hlen] using ht₃
    obtain ⟨G, hG0, hGstep, hGt⟩ := reachIn_trans (reachIn_trans hreach₁ hreach₂) hreach₃
    refine ⟨t₁ + t₂ + t₃, by omega, by omega, G, hG0, hGstep, hGt ▸ hid₃⟩

/-! ### Decoded check, soundness, and completeness -/

private def chromIdenticalB (X Y : List ℕ) : Bool :=
  decide (X = Y) || decide (X = Y.reverse)

private def genomeIdenticalB (G₁ G₂ : Genome) : Bool :=
  G₁.all (fun X => G₂.any (fun Y => chromIdenticalB X Y)) &&
    G₂.all (fun Y => G₁.any (fun X => chromIdenticalB X Y))

private def allChromsPosB (G : Genome) : Bool :=
  G.all fun X => !X.isEmpty && X.all fun g => decide (0 < g)

private def wellFormedB (A B : Genome) : Bool :=
  allChromsPosB A && allChromsPosB B && decide A.flatten.Nodup && decide B.flatten.Nodup &&
    (A.flatten ++ B.flatten).all fun g => decide (2 ≤ (A.flatten ++ B.flatten).count g)

private def chainStart (cert : Certificate) : Genome :=
  (cert.2.map Prod.fst ++ [cert.1]).headD []

private def chainNext (cert : Certificate) : List Genome :=
  (cert.2.map Prod.fst ++ [cert.1]).tail

private def check (i : UnsignedTranslocationDistanceInstance) (cert : Certificate) : Bool :=
  wellFormedB i.1 i.2.1 && !decide (i.2.2 < cert.2.length) &&
    decide (chainStart cert = i.1) && genomeIdenticalB cert.1 i.2.1 &&
    (decide (cert.2.length = (chainNext cert).length) &&
      (cert.2.zip (chainNext cert)).all fun p => stepOk p.1.1 p.1.2 p.2)

private theorem genomeIdenticalB_iff (G₁ G₂ : Genome) :
    genomeIdenticalB G₁ G₂ = true ↔ GenomeIdentical G₁ G₂ := by
  simp [genomeIdenticalB, chromIdenticalB, GenomeIdentical, ChromosomeIdentical]

private theorem wellFormedB_iff (A B : Genome) (K : ℕ) :
    wellFormedB A B = true ↔ WellFormed (A, B, K) := by
  simp only [wellFormedB, allChromsPosB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, decide_eq_true_eq, WellFormed]
  constructor
  · rintro ⟨⟨⟨⟨hA, hB⟩, hndA⟩, hndB⟩, hcnt⟩
    refine ⟨fun X hX => ?_, hndA, ?_⟩
    · rcases List.mem_append.mp hX with h | h
      · exact hA X h
      · exact hB X h
    · refine (List.perm_ext_iff_of_nodup hndA hndB).mpr fun g => ⟨fun hgA => ?_, fun hgB => ?_⟩
      · have h2 := hcnt g (List.mem_append_left _ hgA)
        rw [List.count_append] at h2
        have h1 : A.flatten.count g ≤ 1 := List.nodup_iff_count_le_one.mp hndA g
        exact List.count_pos_iff.mp (by omega)
      · have h2 := hcnt g (List.mem_append_right _ hgB)
        rw [List.count_append] at h2
        have h1 : B.flatten.count g ≤ 1 := List.nodup_iff_count_le_one.mp hndB g
        exact List.count_pos_iff.mp (by omega)
  · rintro ⟨hpos, hndA, hperm⟩
    have hndB : B.flatten.Nodup := (List.Perm.nodup_iff hperm).mp hndA
    refine ⟨⟨⟨⟨fun X hX => hpos X (List.mem_append_left _ hX),
      fun X hX => hpos X (List.mem_append_right _ hX)⟩, hndA⟩, hndB⟩, fun g hg => ?_⟩
    rw [List.count_append]
    have hgA : g ∈ A.flatten := by
      rcases List.mem_append.mp hg with h | h
      · exact h
      · exact hperm.symm.subset h
    have hgB : g ∈ B.flatten := hperm.subset hgA
    have h1 : 0 < A.flatten.count g := List.count_pos_iff.mpr hgA
    have h2 : 0 < B.flatten.count g := List.count_pos_iff.mpr hgB
    omega

private theorem mem_zip_of_getElem {α β : Type} (xs : List α) (ys : List β)
    {k : ℕ} (hx : k < xs.length) (hy : k < ys.length) :
    (xs[k], ys[k]) ∈ xs.zip ys := by
  have hk : k < (xs.zip ys).length := by simp [hx, hy]
  simpa only [List.getElem_zip] using List.getElem_mem hk

private theorem check_sound {i : UnsignedTranslocationDistanceInstance} {cert : Certificate}
    (h : check i cert = true) :
    WellFormed i ∧ UnsignedTranslocationDistanceFeasible i := by
  obtain ⟨A, B, K⟩ := i
  obtain ⟨gLast, pairs⟩ := cert
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, genomeIdenticalB_iff] at h
  obtain ⟨⟨⟨⟨hwfB, htK⟩, hstart⟩, hid⟩, ⟨hlen, hsteps⟩⟩ := h
  have hwf : WellFormed (A, B, K) := (wellFormedB_iff A B K).mp hwfB
  refine ⟨hwf, pairs.length, by dsimp only; omega, ?_⟩
  let full : List Genome := pairs.map Prod.fst ++ [gLast]
  have hfl : full.length = pairs.length + 1 := by simp [full]
  refine ⟨fun s => full.getD s [], ?_, ?_, ?_⟩
  · dsimp only
    have h0 : full.getD 0 [] = full.headD [] := by cases full <;> rfl
    rw [h0]
    exact hstart
  · intro s hs
    dsimp only
    have hsp : s < pairs.length := hs
    have hsn : s < (chainNext (gLast, pairs)).length := by omega
    have hmem := mem_zip_of_getElem pairs (chainNext (gLast, pairs)) hsp hsn
    have hok := hsteps _ hmem
    have hGs : full.getD s [] = pairs[s].1 := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp only [full]
      rw [List.getElem_append_left (by simp [hsp]), List.getElem_map]
    have hGnext : full.getD (s + 1) [] = (chainNext (gLast, pairs))[s] := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact (List.getElem_tail (l := full) hsn).symm
    rw [hGs, hGnext]
    exact (translocation_iff_stepOk _ _).mpr ⟨pairs[s].2, hok⟩
  · dsimp only
    have hGt : full.getD pairs.length [] = gLast := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp only [full]
      rw [List.getElem_append_right (by simp)]
      simp
    rw [hGt]
    exact hid

private theorem check_complete {A B : Genome} {K : ℕ}
    (hwf : WellFormed (A, B, K)) (hfeas : UnsignedTranslocationDistanceFeasible (A, B, K)) :
    ∃ cert : Certificate,
      cert.2.length ≤ 7 * A.flatten.length ∧
      (∀ p ∈ cert.2, p.1.length = A.length ∧ p.1.flatten.Perm A.flatten) ∧
      cert.1.length = A.length ∧ cert.1.flatten.Perm A.flatten ∧
      check (A, B, K) cert = true := by
  classical
  obtain ⟨t, htK, ht7, G, hG0, hGstep, hGid⟩ := feasible_short hwf hfeas
  have hsw : ∀ s : Fin t, ∃ sw : StepWitness, stepOk (G s.1) sw (G (s.1 + 1)) = true :=
    fun s => (translocation_iff_stepOk _ _).mp (hGstep s.1 s.2)
  let pairs : List (Genome × StepWitness) :=
    List.ofFn fun s : Fin t => (G s.1, Classical.choose (hsw s))
  let cert : Certificate := (G t, pairs)
  have hreach (s : ℕ) (hs : s ≤ t) : ReachIn s A (G s) :=
    ⟨G, hG0, fun k hk => hGstep k (by omega), rfl⟩
  have hGinv (s : ℕ) (hs : s ≤ t) : (G s).length = A.length ∧ (G s).flatten.Perm A.flatten :=
    ⟨(reachIn_invariants (hreach s hs)).1, (reachIn_invariants (hreach s hs)).2.1⟩
  refine ⟨cert, by simpa [cert, pairs] using ht7, ?_, (hGinv t le_rfl).1, (hGinv t le_rfl).2, ?_⟩
  · intro p hp
    simp only [cert, pairs, List.mem_ofFn] at hp
    obtain ⟨s, rfl⟩ := hp
    exact hGinv s.1 s.2.le
  · simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, List.all_eq_true, genomeIdenticalB_iff]
    refine ⟨⟨⟨⟨(wellFormedB_iff A B K).mpr hwf, by simp [cert, pairs]; omega⟩, ?_⟩, hGid⟩, ?_, ?_⟩
    · simp only [chainStart, cert, pairs, List.map_ofFn, Function.comp_def]
      cases t with
      | zero => simpa using hG0
      | succ t' => simpa [List.ofFn_succ] using hG0
    · simp [chainNext, cert, pairs]
    · intro x hx
      obtain ⟨k, hk, hxEq⟩ := List.getElem_of_mem hx
      have hkt : k < t := by
        simp only [List.length_zip, cert, pairs, chainNext, List.length_tail, List.length_append,
          List.length_map, List.length_ofFn, List.length_singleton, Nat.add_sub_cancel,
          min_self] at hk
        exact hk
      rw [List.getElem_zip] at hxEq
      have h1 : pairs[k]'(by simp [pairs, hkt]) = (G k, Classical.choose (hsw ⟨k, hkt⟩)) := by
        simp [pairs]
      have h2 : (chainNext cert)[k]'(by simp [chainNext, cert, pairs, hkt]) = G (k + 1) := by
        let full := pairs.map Prod.fst ++ [G t]
        have hfl : full.length = t + 1 := by simp [full, pairs]
        change full.tail[k]'(by simp [hfl, hkt]) = G (k + 1)
        rw [List.getElem_tail]
        by_cases hlt : k + 1 < t
        · simp only [full]
          rw [List.getElem_append_left (by simp [pairs, hlt]), List.getElem_map]
          simp [pairs]
        · have heq : k + 1 = t := by omega
          simp only [full]
          rw [List.getElem_append_right (by simp [pairs]; omega)]
          simp [pairs, heq]
      rw [← hxEq]
      simp only [cert] at h1 h2 ⊢
      rw [h1, h2]
      exact Classical.choose_spec (hsw ⟨k, hkt⟩)

/-! ### Polynomial time on decoded inputs -/

section
open PolyRaw

private theorem polyStepOk :
    PolyRaw (fun p : (Genome × StepWitness) × Genome => stepOk p.1.1 p.1.2 p.2) := by
  have hresult : PolyRaw stepResult := by
    have hrev : PolyRaw (List.reverse (α := ℕ)) := reverse
    unfold stepResult
    fun_prop
  unfold stepOk
  fun_prop

private theorem polyGenomeIdentical :
    PolyRaw (fun p : Genome × Genome => genomeIdenticalB p.1 p.2) := by
  have hrev : PolyRaw (List.reverse (α := ℕ)) := reverse
  unfold genomeIdenticalB chromIdenticalB
  fun_prop

private theorem polyWellFormed : PolyRaw (fun p : Genome × Genome => wellFormedB p.1 p.2) := by
  have hnd (l : List ℕ) : decide l.Nodup = decide (l.dedup = l) := by simp [List.dedup_eq_self]
  simp only [wellFormedB, allChromsPosB, hnd, List.count_eq_length_filter, beq_eq_decide]
  fun_prop

private theorem polyCheck :
    PolyRaw (fun p : UnsignedTranslocationDistanceInstance × Certificate => check p.1 p.2) := by
  have hfull : PolyRaw (fun c : Certificate => c.2.map Prod.fst ++ [c.1]) := by fun_prop
  have hstart : PolyRaw chainStart := headD_comp hfull []
  have hnext : PolyRaw chainNext := hfull.comp tail
  have hpairs : PolyRaw (fun c : Certificate => c.2.zip (chainNext c)) := (pair snd hnext).comp zip
  have hsteps : PolyRaw (fun c : Certificate => (c.2.zip (chainNext c)).all fun p =>
      stepOk p.1.1 p.1.2 p.2) := all_comp hpairs (comp snd polyStepOk)
  unfold check
  refine and_comp (and_comp (and_comp (and_comp ?_ ?_) ?_) ?_) (and_comp ?_ (comp snd hsteps))
  · exact (pair (comp fst fst) (comp fst (comp snd fst))).comp polyWellFormed
  · fun_prop
  · exact decide_eq (comp snd hstart) (comp fst fst)
  · exact (pair (comp snd fst) (comp fst (comp snd fst))).comp polyGenomeIdentical
  · exact decide_eq (length_comp (comp snd snd)) (length_comp (comp snd hnext))

end

/-! ### Certificate size bound -/

private theorem length_bitEncode_genome (G : Genome) :
    (bitEncode G).length = 2 * (bitEncode G.flatten).length + G.length := by
  induction G with
  | nil => rfl
  | cons X G ih =>
    rw [PolyRaw.encode_cons, List.length_append, length_delimit, ih, List.flatten_cons,
      PolyRaw.encode_append, List.length_append, List.length_cons]
    omega

private theorem length_bitEncode_genome_eq {G A : Genome} (hlen : G.length = A.length)
    (hperm : G.flatten.Perm A.flatten) : (bitEncode G).length = (bitEncode A).length := by
  rw [length_bitEncode_genome, length_bitEncode_genome, hlen,
    PolyRaw.encode_list G.flatten, PolyRaw.encode_list A.flatten, List.length_flatten,
    List.length_flatten, (((hperm.map bitEncode).map delimit).map List.length).sum_eq]

private theorem length_bitEncode_stepWitness_le {G G' : Genome} {sw : StepWitness}
    (hok : stepOk G sw G' = true) :
    (bitEncode (G, sw)).length ≤ 24 * (bitEncode G).length + 16 := by
  obtain ⟨⟨L₁, L₂, L₃⟩, ⟨X₁, X₂⟩, ⟨Y₁, Y₂⟩, ⟨isPS, swapped⟩⟩ := sw
  simp only [stepOk, stepResult, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hok
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hG⟩, _⟩ := hok
  have hsub :
      (bitEncode L₁).length + (bitEncode L₂).length + (bitEncode L₃).length +
        (bitEncode X₁).length + (bitEncode X₂).length +
        (bitEncode Y₁).length + (bitEncode Y₂).length ≤ (bitEncode G).length := by
    cases swapped <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hG <;>
      rw [hG] <;> simp only [PolyRaw.encode_append, PolyRaw.encode_cons, PolyRaw.encode_nil,
        List.length_append, length_delimit, List.length_nil] <;> omega
  simp only [PolyRaw.length_encode_prod, PolyRaw.encode_bool, List.length_singleton]
  omega

private theorem length_bitEncode_cert_le {A B : Genome} {K : ℕ} {cert : Certificate}
    (hlen : cert.2.length ≤ 7 * A.flatten.length)
    (hpairs : ∀ p ∈ cert.2, p.1.length = A.length ∧ p.1.flatten.Perm A.flatten)
    (hlast : cert.1.length = A.length ∧ cert.1.flatten.Perm A.flatten)
    (hchk : check (A, B, K) cert = true) :
    (bitEncode cert).length ≤ 1250 * ((bitEncode (A, B, K)).length + 1) ^ 2 := by
  have hA := PolyRaw.length_encode_fst_le (A, B, K)
  have hflat : A.flatten.length ≤ (bitEncode A).length := by
    have := PolyRaw.length_le_encode_list A.flatten
    rw [length_bitEncode_genome]
    omega
  obtain ⟨gLast, pairs⟩ := cert
  dsimp only at hA hlen hpairs hlast
  have hpl := PolyRaw.length_encode_list_le pairs (24 * (bitEncode A).length + 16) fun p hp => by
    have hi := hpairs p hp
    simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    have hkn : k < (chainNext (gLast, pairs)).length := by omega
    have hmem := mem_zip_of_getElem pairs (chainNext (gLast, pairs)) hk hkn
    have hs := length_bitEncode_stepWitness_le (hchk.2.2 _ hmem)
    rw [length_bitEncode_genome_eq hi.1 hi.2] at hs
    exact hs
  rw [PolyRaw.length_encode_prod, length_bitEncode_genome_eq hlast.1 hlast.2]
  set X := (bitEncode (A, B, K)).length
  have hmul := hpl.trans (Nat.mul_le_mul (show pairs.length ≤ 7 * X by omega)
    (show 2 * (24 * (bitEncode A).length + 16) + 1 ≤ 48 * X + 33 by omega))
  nlinarith

/-! ### Main theorem -/

/-- **UNSIGNED TRANSLOCATION DISTANCE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem unsignedTranslocationDistance_mem_NP :
    unsignedTranslocationDistanceDec ∈ Cslib.Complexity.NP := by
  classical
  have hinst : PolyCanonical UnsignedTranslocationDistanceInstance := by
    repeat' first | apply polyCanonical_prod | apply polyCanonical_list | exact polyCanonical_nat
  have hinst' : PolyDecodable UnsignedTranslocationDistanceInstance := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  have hcert : PolyCanonical Certificate := by
    repeat' first
      | apply polyCanonical_prod
      | apply polyCanonical_list
      | exact polyCanonical_nat
      | exact polyCanonical_bool
  have hcert' : PolyDecodable Certificate := by
    repeat' first
      | apply polyDecodable_prod
      | apply polyDecodable_list
      | exact polyDecodable_nat
      | exact polyDecodable_bool
  refine mem_NP_of_polyRaw hinst hinst' hcert hcert'
    (P := fun i => WellFormed i ∧ UnsignedTranslocationDistanceFeasible i) ?_ polyCheck
    (fun _ _ => check_sound) (Polynomial.C 1250 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := UnsignedTranslocationDistanceInstance) x <;>
      simp [unsignedTranslocationDistanceDec, hx]
  · rintro ⟨A, B, K⟩ ⟨hwf, hfeas⟩
    obtain ⟨cert, hlen, hpairs, hlast1, hlast2, hchk⟩ := check_complete hwf hfeas
    refine ⟨cert, hchk, ?_⟩
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using
      length_bitEncode_cert_le hlen hpairs ⟨hlast1, hlast2⟩ hchk

end MetaMathlibExt.Complexity.NPComplete.UnsignedTranslocationDistance
