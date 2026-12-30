/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SyntenicDistanceDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Fold
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr

/-!
# SYNTENIC DISTANCE belongs to NP

This module proves `syntenicDistance_mem_NP`: the decision problem `syntenicDistanceDec` of
`CSLibExt.Complexity.NPComplete.SyntenicDistanceDefs` belongs to `Cslib.Complexity.NP`.
-/

-- The certificate is a list of move records followed by a list of swap records. A record
-- `(A, B, C, P₁, P₂, Q₁, Q₂)` of chromosome lists stands for the list `A ++ P₁ ++ B ++ P₂ ++ C`
-- before the step and `A ++ Q₁ ++ B ++ Q₂ ++ C` after it. A move record has one chromosome in
-- `P₁` and in `Q₁`, at most one in `P₂` and in `Q₂`, not both of these empty, only nonempty
-- chromosomes in its blocks, and the same genes on both sides: it is a translocation, a fission
-- or a fusion. A swap record has `Q₁` equal to `P₂` and `Q₂` equal to `P₁` chromosome by
-- chromosome as sets, so it only reorders. Consecutive records, and the two ends `G₁` and `G₂`,
-- are compared chromosome by chromosome as sets. There are at most `K` move records.
--
-- Moves keep the union of the chromosomes. When the instance is well-formed, fusing all of `G₁`
-- and splitting into `G₂` gives a move sequence of length below `|G₁| + |G₂|`, so a shortest
-- sequence is short whatever `K` is. In the witness built by `complete` with `m` moves, each
-- intermediate list has at most `|G₁| + m` chromosomes, each a list of distinct genes of `G₁`.
-- The final `|G₂|` swap records put the chromosomes in the order of `G₂`.

namespace MetaMathlibExt.Complexity.NPComplete.SyntenicDistance

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Genomes of chromosome lists and move sequences -/

private abbrev Chroms : Type := List (List ℕ)

private theorem genome_cons (c : List ℕ) (L : Chroms) :
    genome (c :: L) = c.toFinset ::ₘ genome L := rfl

private theorem genome_append (L M : Chroms) : genome (L ++ M) = genome L + genome M := by
  simp [genome]

private theorem genome_mid (A B : Chroms) (q : List ℕ) :
    genome (A ++ q :: B) = q.toFinset ::ₘ genome (A ++ B) := by
  rw [genome_append, genome_cons, Multiset.add_cons, genome_append]

private theorem genome_blocks (A P B Q C : Chroms) :
    genome (A ++ P ++ B ++ Q ++ C) = genome P + genome Q + genome (A ++ B ++ C) := by
  simp only [genome_append]
  abel

private theorem genome_one_one (a b : List ℕ) (R : Multiset (Finset ℕ)) :
    genome [a] + genome [b] + R = a.toFinset ::ₘ b.toFinset ::ₘ R := by
  change (a.toFinset ::ₘ 0) + (b.toFinset ::ₘ 0) + R = _
  simp only [Multiset.cons_add, zero_add]

private theorem genome_one_nil (a : List ℕ) (R : Multiset (Finset ℕ)) :
    genome [a] + genome [] + R = a.toFinset ::ₘ R := by
  change (a.toFinset ::ₘ 0) + 0 + R = _
  simp only [Multiset.cons_add, zero_add, add_zero]

private theorem nonempty_of_ne {c : List ℕ} (h : c ≠ []) : c.toFinset.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr (by simpa using h)

private theorem ne_of_nonempty {c : List ℕ} (h : c.toFinset.Nonempty) : c ≠ [] := by
  rintro rfl
  simp at h

/-- `n` moves lead from `X` to `Y`. -/
private inductive Path : ℕ → Multiset (Finset ℕ) → Multiset (Finset ℕ) → Prop
  | refl (X : Multiset (Finset ℕ)) : Path 0 X X
  | step {n : ℕ} {X Y Z : Multiset (Finset ℕ)} : Move X Y → Path n Y Z → Path (n + 1) X Z

private theorem Path.trans {a b : ℕ} {X Y Z : Multiset (Finset ℕ)} (h : Path a X Y)
    (k : Path b Y Z) : Path (a + b) X Z := by
  induction h with
  | refl => simpa using k
  | step m _ ih => rw [Nat.add_right_comm]; exact .step m (ih k)

private theorem move_cons (S : Finset ℕ) {X Y : Multiset (Finset ℕ)} (h : Move X Y) :
    Move (S ::ₘ X) (S ::ₘ Y) := by
  cases h with
  | translocation R S₁ S₂ T₁ T₂ a b c d e =>
    have m := Move.translocation (S ::ₘ R) S₁ S₂ T₁ T₂ a b c d e
    rwa [Multiset.cons_swap S₂ S, Multiset.cons_swap S₁ S, Multiset.cons_swap T₂ S,
      Multiset.cons_swap T₁ S] at m
  | fission R S₁ T₁ T₂ a b c e =>
    have m := Move.fission (S ::ₘ R) S₁ T₁ T₂ a b c e
    rwa [Multiset.cons_swap S₁ S, Multiset.cons_swap T₂ S, Multiset.cons_swap T₁ S] at m
  | fusion R S₁ S₂ T₁ a b e =>
    have m := Move.fusion (S ::ₘ R) S₁ S₂ T₁ a b e
    rwa [Multiset.cons_swap S₂ S, Multiset.cons_swap S₁ S, Multiset.cons_swap T₁ S] at m

private theorem Path.cons (S : Finset ℕ) {n : ℕ} {X Y : Multiset (Finset ℕ)} (h : Path n X Y) :
    Path n (S ::ₘ X) (S ::ₘ Y) := by
  induction h with
  | refl => exact .refl _
  | step m _ ih => exact .step (move_cons S m) ih

private theorem path_of_seq {m : ℕ} {g : ℕ → Multiset (Finset ℕ)}
    (h : ∀ j < m, Move (g j) (g (j + 1))) : Path m (g 0) (g m) := by
  induction m generalizing g with
  | zero => exact .refl _
  | succ m ih =>
    exact .step (h 0 (Nat.succ_pos _))
      (ih (g := fun j => g (j + 1)) fun j hj => h (j + 1) (by omega))

private theorem seq_of_path {n : ℕ} {X Y : Multiset (Finset ℕ)} (h : Path n X Y) :
    ∃ g : ℕ → Multiset (Finset ℕ), g 0 = X ∧ g n = Y ∧ ∀ j < n, Move (g j) (g (j + 1)) := by
  induction h with
  | refl X => exact ⟨fun _ => X, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | @step n X Y Z m _ ih =>
    obtain ⟨g, h0, hn, hg⟩ := ih
    refine ⟨fun j => if j = 0 then X else g (j - 1), by simp, by simpa using hn, fun j hj => ?_⟩
    cases j with
    | zero => simpa [h0] using m
    | succ j => simpa using hg j (by omega)

private theorem move_sup {X Y : Multiset (Finset ℕ)} (h : Move X Y) : X.sup = Y.sup := by
  cases h with
  | translocation R S₁ S₂ T₁ T₂ _ _ _ _ e =>
    simp only [Multiset.sup_cons, ← Finset.union_assoc, e]
  | fission R S₁ T₁ T₂ _ _ _ e =>
    simp only [Multiset.sup_cons, ← Finset.union_assoc, e]
  | fusion R S₁ S₂ T₁ _ _ e =>
    subst e
    simp only [Multiset.sup_cons, ← Finset.union_assoc]

private theorem sup_genome : ∀ G : Chroms, (genome G).sup = G.flatten.toFinset
  | [] => rfl
  | c :: G => by
    rw [genome_cons, Multiset.sup_cons, sup_genome G, List.flatten_cons, List.toFinset_append]

/-! ### A move sequence of length below `|G₁| + |G₂|` -/

private theorem fuse : ∀ G : Chroms, G ≠ [] → (∀ c ∈ G, c ≠ []) →
    Path (G.length - 1) (genome G) (G.flatten.toFinset ::ₘ 0)
  | [], h, _ => absurd rfl h
  | [c], _, _ => by simpa [genome] using Path.refl (c.toFinset ::ₘ 0)
  | c :: d :: G, _, hne => by
    have ih := fuse (d :: G) (List.cons_ne_nil _ _) fun e he => hne e (List.mem_cons_of_mem _ he)
    have hc := nonempty_of_ne (hne c (by simp))
    have hd : ((d :: G).flatten).toFinset.Nonempty :=
      nonempty_of_ne (by simp [hne d (by simp)])
    have m := Move.fusion 0 c.toFinset (d :: G).flatten.toFinset _ hc hd rfl
    have p := (ih.cons c.toFinset).trans (.step m (.refl _))
    have e : (c :: d :: G).length - 1 = (d :: G).length - 1 + (0 + 1) := by simp
    rw [e, genome_cons, List.flatten_cons, List.toFinset_append]
    exact p

private theorem split : ∀ G : Chroms, G ≠ [] → (∀ c ∈ G, c ≠ []) →
    Path (G.length - 1) (G.flatten.toFinset ::ₘ 0) (genome G)
  | [], h, _ => absurd rfl h
  | [c], _, _ => by simpa [genome] using Path.refl (c.toFinset ::ₘ 0)
  | c :: d :: G, _, hne => by
    have ih := split (d :: G) (List.cons_ne_nil _ _) fun e he => hne e (List.mem_cons_of_mem _ he)
    have hc := nonempty_of_ne (hne c (by simp))
    have hd : ((d :: G).flatten).toFinset.Nonempty :=
      nonempty_of_ne (by simp [hne d (by simp)])
    have m := Move.fission 0 (c.toFinset ∪ (d :: G).flatten.toFinset) c.toFinset
      (d :: G).flatten.toFinset (hc.mono Finset.subset_union_left) hc hd rfl
    have p := Path.step m (ih.cons c.toFinset)
    have e : (c :: d :: G).length - 1 = (d :: G).length - 1 + 1 := by simp
    rw [e, genome_cons, List.flatten_cons, List.toFinset_append]
    exact p

private theorem canonical {i : SyntenicDistanceInstance} (h : WellFormed i) :
    Path (i.1.length - 1 + (i.2.1.length - 1)) (genome i.1) (genome i.2.1) := by
  obtain ⟨h1, h2, hc, he⟩ := h
  have f := fuse i.1 h1 fun c hc' => (hc c (List.mem_append_left _ hc')).1
  have s := split i.2.1 h2 fun c hc' => (hc c (List.mem_append_right _ hc')).1
  rw [he] at f
  exact f.trans s

private theorem short_path {i : SyntenicDistanceInstance} (hw : WellFormed i)
    (hf : SyntenicDistanceFeasible i) :
    ∃ m ≤ i.2.2, m ≤ i.1.length + i.2.1.length ∧ Path m (genome i.1) (genome i.2.1) := by
  obtain ⟨m, hm, g, h0, h1, hg⟩ := hf
  have p := path_of_seq hg
  rw [h0, h1] at p
  by_cases hs : m ≤ i.1.length + i.2.1.length
  · exact ⟨m, hm, hs, p⟩
  · exact ⟨_, by omega, by omega, canonical hw⟩

/-! ### Records and the certificate predicate -/

/-- `(A, B, C, P₁, P₂, Q₁, Q₂)`: the blocks `P₁, P₂` of `A ++ P₁ ++ B ++ P₂ ++ C` become
`Q₁, Q₂`. -/
private abbrev Rec := Chroms × Chroms × Chroms × Chroms × Chroms × Chroms × Chroms

private abbrev Cert := List Rec × List Rec

private def before (r : Rec) : Chroms := r.1 ++ r.2.2.2.1 ++ r.2.1 ++ r.2.2.2.2.1 ++ r.2.2.1

private def after (r : Rec) : Chroms := r.1 ++ r.2.2.2.2.2.1 ++ r.2.1 ++ r.2.2.2.2.2.2 ++ r.2.2.1

/-- Two chromosome lists agree position by position as sets of genes. -/
private def Sim (L M : Chroms) : Prop :=
  List.Forall₂ (fun c d : List ℕ => c.toFinset = d.toFinset) L M

private theorem Sim.refl : ∀ L : Chroms, Sim L L
  | [] => .nil
  | _ :: L => .cons rfl (Sim.refl L)

private theorem Sim.trans {L M N : Chroms} (h : Sim L M) (k : Sim M N) : Sim L N := by
  induction h generalizing N with
  | nil => exact k
  | cons e _ ih =>
    cases k with
    | cons e' k' => exact .cons (e.trans e') (ih k')

private theorem Sim.genome {L M : Chroms} (h : Sim L M) : genome L = genome M := by
  induction h with
  | nil => rfl
  | cons e _ ih => rw [genome_cons, genome_cons, e, ih]

private def MoveOK (r : Rec) : Prop :=
  r.2.2.2.1.length = 1 ∧ r.2.2.2.2.2.1.length = 1 ∧ r.2.2.2.2.1.length ≤ 1 ∧
    r.2.2.2.2.2.2.length ≤ 1 ∧ (r.2.2.2.2.1 ≠ [] ∨ r.2.2.2.2.2.2 ≠ []) ∧
    (∀ c ∈ r.2.2.2.1 ++ r.2.2.2.2.1 ++ (r.2.2.2.2.2.1 ++ r.2.2.2.2.2.2), c ≠ []) ∧
    (r.2.2.2.1 ++ r.2.2.2.2.1).flatten.toFinset =
      (r.2.2.2.2.2.1 ++ r.2.2.2.2.2.2).flatten.toFinset

private def SwapOK (r : Rec) : Prop := Sim r.2.2.2.2.2.1 r.2.2.2.2.1 ∧ Sim r.2.2.2.2.2.2 r.2.2.2.1

/-- The records lead from `L` to `M`, each comparison chromosome by chromosome as sets. -/
private def Linked : Chroms → List Rec → Chroms → Prop
  | L, [], M => Sim L M
  | L, r :: rs, M => Sim L (before r) ∧ Linked (after r) rs M

private def accept (i : SyntenicDistanceInstance) (c : Cert) : Prop :=
  WellFormed i ∧ c.1.length ≤ i.2.2 ∧ (∀ r ∈ c.1, MoveOK r) ∧ (∀ r ∈ c.2, SwapOK r) ∧
    Linked i.1 (c.1 ++ c.2) i.2.1

private theorem eq_single {P : Chroms} (h : P.length = 1) : ∃ p, P = [p] := by
  match P, h with
  | [p], _ => exact ⟨p, rfl⟩

private theorem eq_nil_or_single {P : Chroms} (h : P.length ≤ 1) : P = [] ∨ ∃ p, P = [p] := by
  match P, h with
  | [], _ => exact .inl rfl
  | [p], _ => exact .inr ⟨p, rfl⟩

private theorem move_of_ok {r : Rec} (h : MoveOK r) :
    Move (genome (before r)) (genome (after r)) := by
  obtain ⟨A, B, C, P, Q, S, T⟩ := r
  obtain ⟨hP, hS, hQ, hT, hne, hc, he⟩ := h
  simp only [before, after] at *
  rw [genome_blocks, genome_blocks]
  obtain ⟨p, rfl⟩ := eq_single hP
  obtain ⟨s, rfl⟩ := eq_single hS
  have np := nonempty_of_ne (hc p (by simp))
  have ns := nonempty_of_ne (hc s (by simp))
  rcases eq_nil_or_single hQ with rfl | ⟨q, rfl⟩ <;>
    rcases eq_nil_or_single hT with rfl | ⟨t, rfl⟩
  · simp at hne
  · rw [genome_one_nil, genome_one_one]
    exact Move.fission _ _ _ _ np ns (nonempty_of_ne (hc t (by simp)))
      (by simpa [List.toFinset_append] using he.symm)
  · rw [genome_one_one, genome_one_nil]
    exact Move.fusion _ _ _ _ np (nonempty_of_ne (hc q (by simp)))
      (by simpa [List.toFinset_append] using he.symm)
  · rw [genome_one_one, genome_one_one]
    exact Move.translocation _ _ _ _ _ np (nonempty_of_ne (hc q (by simp))) ns
      (nonempty_of_ne (hc t (by simp))) (by simpa [List.toFinset_append] using he.symm)

private theorem genome_swap {r : Rec} (h : SwapOK r) : genome (before r) = genome (after r) := by
  obtain ⟨A, B, C, P, Q, S, T⟩ := r
  obtain ⟨h₁, h₂⟩ := h
  simp only [before, after, genome_blocks, h₁.genome, h₂.genome]
  abel

private theorem sound_swaps {ss : List Rec} (hs : ∀ r ∈ ss, SwapOK r) :
    ∀ {L M : Chroms}, Linked L ss M → genome L = genome M := by
  induction ss with
  | nil => exact fun h => Sim.genome h
  | cons r ss ih =>
    intro L M h
    rw [h.1.genome, genome_swap (hs r (by simp)),
      ih (fun r' hr' => hs r' (by simp [hr'])) h.2]

private theorem sound_moves {ss : List Rec} (hs : ∀ r ∈ ss, SwapOK r) :
    ∀ {ms : List Rec}, (∀ r ∈ ms, MoveOK r) → ∀ {L M : Chroms}, Linked L (ms ++ ss) M →
      Path ms.length (genome L) (genome M)
  | [], _, _, _, h => by
    rw [sound_swaps hs h]
    exact .refl _
  | r :: _, hm, _, _, h => by
    rw [h.1.genome]
    exact .step (move_of_ok (hm r (by simp)))
      (sound_moves hs (fun r' hr' => hm r' (by simp [hr'])) h.2)

private theorem sound {i : SyntenicDistanceInstance} {c : Cert} (h : accept i c) :
    WellFormed i ∧ SyntenicDistanceFeasible i := by
  obtain ⟨hw, hk, hm, hs, hl⟩ := h
  obtain ⟨g, h0, h1, hg⟩ := seq_of_path (sound_moves hs hm hl)
  exact ⟨hw, c.1.length, hk, g, h0, h1, hg⟩

/-! ### Building a certificate from a move sequence -/

/-- The records lead from `L` to `M` with exact equalities. -/
private def Exact : Chroms → List Rec → Chroms → Prop
  | L, [], M => L = M
  | L, r :: rs, M => before r = L ∧ Exact (after r) rs M

private theorem Exact.append : ∀ {xs : List Rec} {L M N : Chroms}, Exact L xs M →
    ∀ {ys : List Rec}, Exact M ys N → Exact L (xs ++ ys) N
  | [], _, _, _, h, _, k => by
    subst h
    exact k
  | _ :: _, _, _, _, h, _, k => ⟨h.1, Exact.append h.2 k⟩

private theorem linked_of_exact : ∀ {rs : List Rec} {G L M H : Chroms}, Sim G L → Exact L rs M →
    Sim M H → Linked G rs H
  | [], _, _, _, _, g, e, h => by
    subst e
    exact g.trans h
  | _ :: _, _, _, _, _, g, e, h => ⟨by rw [e.1]; exact g, linked_of_exact (Sim.refl _) e.2 h⟩

/-- At most `N` chromosomes, each a list of distinct genes of `U`. -/
private def Small (U : Finset ℕ) (N : ℕ) (L : Chroms) : Prop :=
  L.length ≤ N ∧ ∀ c ∈ L, c.Nodup ∧ ∀ a ∈ c, a ∈ U

private theorem Small.sub {U : Finset ℕ} {N : ℕ} {L K : Chroms} (h : Small U N L)
    (hl : K.length ≤ L.length) (hm : ∀ c ∈ K, c ∈ L) : Small U N K :=
  ⟨hl.trans h.1, fun c hc => h.2 c (hm c hc)⟩

private def RecSmall (U : Finset ℕ) (N : ℕ) (r : Rec) : Prop :=
  Small U N r.1 ∧ Small U N r.2.1 ∧ Small U N r.2.2.1 ∧ Small U N r.2.2.2.1 ∧
    Small U N r.2.2.2.2.1 ∧ Small U N r.2.2.2.2.2.1 ∧ Small U N r.2.2.2.2.2.2

private theorem split_one {L : Chroms} {S : Finset ℕ} {R : Multiset (Finset ℕ)}
    (h : genome L = S ::ₘ R) :
    ∃ A p C, L = A ++ [p] ++ C ∧ p.toFinset = S ∧ genome (A ++ C) = R := by
  have hS : S ∈ genome L := by rw [h]; simp
  simp only [genome, Multiset.mem_coe, List.mem_map] at hS
  obtain ⟨p, hp, rfl⟩ := hS
  obtain ⟨A, C, rfl⟩ := List.append_of_mem hp
  refine ⟨A, p, C, by simp, rfl, ?_⟩
  rw [genome_mid] at h
  exact (Multiset.cons_inj_right _).mp h

private theorem split_two {L : Chroms} {S₁ S₂ : Finset ℕ} {R : Multiset (Finset ℕ)}
    (h : genome L = S₁ ::ₘ S₂ ::ₘ R) :
    ∃ A p B q C, L = A ++ [p] ++ B ++ [q] ++ C ∧
      ((p.toFinset = S₁ ∧ q.toFinset = S₂) ∨ (p.toFinset = S₂ ∧ q.toFinset = S₁)) ∧
      genome (A ++ B ++ C) = R := by
  obtain ⟨A₀, p, C₀, rfl, hp, h₀⟩ := split_one h
  have hS : S₂ ∈ genome (A₀ ++ C₀) := by rw [h₀]; simp
  simp only [genome, Multiset.mem_coe, List.mem_map, List.mem_append] at hS
  obtain ⟨q, hq | hq, rfl⟩ := hS
  · obtain ⟨A, B, rfl⟩ := List.append_of_mem hq
    refine ⟨A, q, B, p, C₀, by simp, .inr ⟨rfl, hp⟩, ?_⟩
    have e : genome (A ++ q :: (B ++ C₀)) = q.toFinset ::ₘ R := by simpa using h₀
    rw [genome_mid] at e
    simpa using (Multiset.cons_inj_right _).mp e
  · obtain ⟨B, C, rfl⟩ := List.append_of_mem hq
    refine ⟨A₀, p, B, q, C, by simp, .inl ⟨hp, rfl⟩, ?_⟩
    have e : genome (A₀ ++ B ++ q :: C) = q.toFinset ::ₘ R := by simpa using h₀
    rw [genome_mid] at e
    exact (Multiset.cons_inj_right _).mp e

private theorem small_sort {U : Finset ℕ} {N : ℕ} {T : Finset ℕ} (hT : T ⊆ U) (hN : 1 ≤ N) :
    Small U N [T.sort (· ≤ ·)] :=
  ⟨by simpa using hN, by
    intro c hc
    rw [List.mem_singleton] at hc
    subst hc
    exact ⟨T.sort_nodup _, fun a ha => hT ((Finset.mem_sort _).mp ha)⟩⟩

private theorem sort_toFinset (T : Finset ℕ) : (T.sort (· ≤ ·)).toFinset = T :=
  Finset.sort_toFinset _ _

private theorem step_rec {U : Finset ℕ} {N : ℕ} {L : Chroms} {Y : Multiset (Finset ℕ)}
    (hm : Move (genome L) Y) (hL : Small U N L) (hY : ∀ T ∈ Y, T ⊆ U)
    (hN : L.length + 1 ≤ N) :
    ∃ r : Rec, MoveOK r ∧ before r = L ∧ genome (after r) = Y ∧
      (after r).length ≤ L.length + 1 ∧ Small U N (after r) ∧ RecSmall U N r := by
  have hN1 : 1 ≤ N := by omega
  generalize hX : genome L = X at hm
  cases hm with
  | translocation R S₁ S₂ T₁ T₂ n₁ n₂ n₃ n₄ e =>
    obtain ⟨A, p, B, q, C, rfl, hpq, hR⟩ := split_two hX
    have hT₁ := small_sort (hY T₁ (by simp)) hN1
    have hT₂ := small_sort (hY T₂ (by simp)) hN1
    have hp : p.toFinset ∪ q.toFinset = S₁ ∪ S₂ := by
      rcases hpq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂, Finset.union_comm]
    have np : p ≠ [] := ne_of_nonempty (by rcases hpq with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;> simpa [h₁])
    have nq : q ≠ [] := ne_of_nonempty (by rcases hpq with ⟨-, h₂⟩ | ⟨-, h₂⟩ <;> simpa [h₂])
    refine ⟨(A, B, C, [p], [q], [T₁.sort (· ≤ ·)], [T₂.sort (· ≤ ·)]),
      ⟨rfl, rfl, by simp, by simp, .inl (by simp), ?_, ?_⟩, rfl, ?_, by simp [after],
      ⟨by
        have h := hL.1
        simp only [after, List.length_append, List.length_cons, List.length_nil] at h ⊢
        omega, ?_⟩, ?_⟩
    · intro c hc
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with (rfl | rfl) | (rfl | rfl)
      · exact np
      · exact nq
      · exact ne_of_nonempty (by simpa [sort_toFinset] using n₃)
      · exact ne_of_nonempty (by simpa [sort_toFinset] using n₄)
    · simp [List.toFinset_append, hp, e]
    · rw [after, genome_blocks, genome_one_one, sort_toFinset, sort_toFinset, hR]
    · intro c hc
      simp only [after, List.mem_append, List.mem_singleton] at hc
      rcases hc with (((hc | rfl) | hc) | rfl) | hc
      · exact hL.2 c (by simp [hc])
      · exact hT₁.2 _ (by simp)
      · exact hL.2 c (by simp [hc])
      · exact hT₂.2 _ (by simp)
      · exact hL.2 c (by simp [hc])
    · refine ⟨hL.sub (by simp) (by simp +contextual), hL.sub (by simp; omega)
        (by simp +contextual), hL.sub (by simp; omega) (by simp +contextual),
        hL.sub (by simp; omega) (by simp), hL.sub (by simp; omega) (by simp), hT₁, hT₂⟩
  | fission R S₁ T₁ T₂ n₁ n₂ n₃ e =>
    obtain ⟨A, p, C, rfl, hp, hR⟩ := split_one hX
    have hT₁ := small_sort (hY T₁ (by simp)) hN1
    have hT₂ := small_sort (hY T₂ (by simp)) hN1
    have np : p ≠ [] := ne_of_nonempty (by simpa [hp])
    refine ⟨(A, [], C, [p], [], [T₁.sort (· ≤ ·)], [T₂.sort (· ≤ ·)]),
      ⟨rfl, rfl, by simp, by simp, .inr (by simp), ?_, ?_⟩, by simp [before], ?_,
      by simp [after]; omega, ⟨by
        have h := hN
        simp only [after, List.length_append, List.length_cons, List.length_nil] at h ⊢
        omega, ?_⟩, ?_⟩
    · intro c hc
      simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact np
      · exact ne_of_nonempty (by simpa [sort_toFinset] using n₂)
      · exact ne_of_nonempty (by simpa [sort_toFinset] using n₃)
    · simp [List.toFinset_append, hp, e]
    · rw [after, genome_blocks, genome_one_one, sort_toFinset, sort_toFinset]
      simpa using hR
    · intro c hc
      simp only [after, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hc
      rcases hc with ((hc | rfl) | rfl) | hc
      · exact hL.2 c (by simp [hc])
      · exact hT₁.2 _ (by simp)
      · exact hT₂.2 _ (by simp)
      · exact hL.2 c (by simp [hc])
    · refine ⟨hL.sub (by simp) (by simp +contextual), hL.sub (by simp) (by simp),
        hL.sub (by simp; omega) (by simp +contextual), hL.sub (by simp; omega) (by simp),
        hL.sub (by simp) (by simp), hT₁, hT₂⟩
  | fusion R S₁ S₂ T₁ n₁ n₂ e =>
    obtain ⟨A, p, B, q, C, rfl, hpq, hR⟩ := split_two hX
    have hT₁ := small_sort (hY T₁ (by simp)) hN1
    have hp : p.toFinset ∪ q.toFinset = S₁ ∪ S₂ := by
      rcases hpq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂, Finset.union_comm]
    have np : p ≠ [] := ne_of_nonempty (by rcases hpq with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;> simpa [h₁])
    have nq : q ≠ [] := ne_of_nonempty (by rcases hpq with ⟨-, h₂⟩ | ⟨-, h₂⟩ <;> simpa [h₂])
    refine ⟨(A, B, C, [p], [q], [T₁.sort (· ≤ ·)], []),
      ⟨rfl, rfl, by simp, by simp, .inl (by simp), ?_, ?_⟩, rfl, ?_, by simp [after]; omega,
      ⟨by
        have h := hL.1
        simp only [after, List.length_append, List.length_cons, List.length_nil] at h ⊢
        omega, ?_⟩, ?_⟩
    · intro c hc
      simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hc
      rcases hc with (rfl | rfl) | rfl
      · exact np
      · exact nq
      · exact ne_of_nonempty (by simpa [sort_toFinset, e] using n₁.mono Finset.subset_union_left)
    · simp [List.toFinset_append, hp, e]
    · rw [after, genome_blocks, genome_one_nil, sort_toFinset, hR, e]
    · intro c hc
      simp only [after, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hc
      rcases hc with ((hc | rfl) | hc) | hc
      · exact hL.2 c (by simp [hc])
      · exact hT₁.2 _ (by simp)
      · exact hL.2 c (by simp [hc])
      · exact hL.2 c (by simp [hc])
    · refine ⟨hL.sub (by simp) (by simp +contextual), hL.sub (by simp; omega)
        (by simp +contextual), hL.sub (by simp; omega) (by simp +contextual),
        hL.sub (by simp; omega) (by simp), hL.sub (by simp; omega) (by simp), hT₁,
        hL.sub (by simp) (by simp)⟩

private theorem build_moves {U : Finset ℕ} {N : ℕ} {n : ℕ} {X Y : Multiset (Finset ℕ)}
    (h : Path n X Y) : X.sup = U → ∀ L : Chroms, genome L = X → Small U N L →
      L.length + n ≤ N → ∃ (ms : List Rec) (M : Chroms), ms.length = n ∧
        (∀ r ∈ ms, MoveOK r) ∧ Exact L ms M ∧ genome M = Y ∧ Small U N M ∧
        ∀ r ∈ ms, RecSmall U N r := by
  induction h with
  | refl X => exact fun _ L hL hs _ => ⟨[], L, rfl, by simp, rfl, hL, hs, by simp⟩
  | @step n X Y Z m _ ih =>
    intro hU L hL hs hn
    subst hL
    have hY : ∀ T ∈ Y, T ⊆ U := fun T hT => by
      have := Multiset.le_sup hT
      rwa [← move_sup m, hU] at this
    obtain ⟨r, ok, hb, ha, hlen, hsa, hr⟩ := step_rec m hs hY (by omega)
    obtain ⟨ms, M, hl, hok, he, hg, hsm, hrs⟩ :=
      ih ((move_sup m).symm.trans hU) (after r) ha hsa (by omega)
    refine ⟨r :: ms, M, by simp [hl], ?_, ⟨hb, he⟩, hg, hsm, ?_⟩
    · intro r' hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact ok
      · exact hok r' hr'
    · intro r' hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact hr
      · exact hrs r' hr'

private theorem build_swaps {U : Finset ℕ} {N : ℕ} : ∀ (G Pre L : Chroms),
    genome L = genome G → Small U N (Pre ++ L) →
    ∃ (ss : List Rec) (M : Chroms), ss.length = G.length ∧ (∀ r ∈ ss, SwapOK r) ∧
      Exact (Pre ++ L) ss (Pre ++ M) ∧ Sim M G ∧ ∀ r ∈ ss, RecSmall U N r
  | [], Pre, L, h, _ => by
    have hL : L = [] := by simpa [genome] using h
    subst hL
    exact ⟨[], [], rfl, by simp, rfl, .nil, by simp⟩
  | g :: G, Pre, L, h, hs => by
    rw [genome_cons] at h
    obtain ⟨A, l, C, rfl, hl, hAC⟩ := split_one h
    have hs' : Small U N (Pre ++ [l] ++ (A ++ C)) :=
      hs.sub (by simp [Nat.add_assoc]) (by
        intro c hc; simp only [List.mem_append, List.mem_singleton] at hc ⊢; tauto)
    obtain ⟨ss, M, hl', hok, he, hsim, hrs⟩ := build_swaps G (Pre ++ [l]) (A ++ C) hAC hs'
    refine ⟨(Pre, [], C, A, [l], [l], A) :: ss, l :: M, by simp [hl'], ?_, ⟨by simp [before], ?_⟩,
      .cons hl hsim, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨Sim.refl _, Sim.refl _⟩
      · exact hok r hr
    · have e₁ : after (Pre, [], C, A, [l], [l], A) = Pre ++ [l] ++ (A ++ C) := by simp [after]
      have e₂ : Pre ++ l :: M = Pre ++ [l] ++ M := by simp
      rw [e₁, e₂]
      exact he
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · refine ⟨hs.sub (by simp) (by simp +contextual), hs.sub (by simp) (by simp),
          hs.sub (by simp; omega) (by simp +contextual), hs.sub (by simp; omega)
          (by simp +contextual), hs.sub (by simp; omega) (by simp),
          hs.sub (by simp; omega) (by simp), hs.sub (by simp; omega) (by simp +contextual)⟩
      · exact hrs r hr

/-! ### Polynomial-time tests on decoded records -/

-- Add an endpoint record at either end so that a single zip compares all neighbours.
private def endpoint (G : Chroms) : Rec := (G, [], [], [], [], [], [])

private theorem linked_iff (G H : Chroms) (rs : List Rec) :
    Linked G rs H ↔ List.Forall₂ (fun r s => Sim (after r) (before s))
      (endpoint G :: rs) (rs ++ [endpoint H]) := by
  have chain (s e : Rec) : Linked (after s) rs (before e) ↔
      List.Forall₂ (fun r t => Sim (after r) (before t)) (s :: rs) (rs ++ [e]) := by
    induction rs generalizing s with
    | nil => simp [Linked]
    | cons r rs ih => rw [Linked, List.cons_append, List.forall₂_cons, ih r]
  simpa [endpoint, before, after] using chain (endpoint G) (endpoint H)

private def sameGenes (a b : List ℕ) : Bool :=
  a.all (fun x => decide (x ∈ b)) && b.all (fun x => decide (x ∈ a))

private def sameChroms (L M : Chroms) : Bool :=
  decide (L.length = M.length) && (L.zip M).all fun p => sameGenes p.1 p.2

private def check (z : SyntenicDistanceInstance × Cert) : Bool :=
  let i := z.1
  let rs := z.2.1 ++ z.2.2
  decide (0 < i.1.length) && decide (0 < i.2.1.length) &&
    ((i.1 ++ i.2.1).all fun c => decide (0 < c.length) && decide c.Nodup) &&
    sameGenes i.1.flatten i.2.1.flatten && decide (z.2.1.length ≤ i.2.2) &&
    (z.2.1.all fun r =>
      let p := r.2.2.2.1
      let q := r.2.2.2.2.1
      let s := r.2.2.2.2.2.1
      let t := r.2.2.2.2.2.2
      decide (p.length = 1) && decide (s.length = 1) && decide (q.length ≤ 1) &&
        decide (t.length ≤ 1) && (decide (0 < q.length) || decide (0 < t.length)) &&
        ((p ++ q ++ (s ++ t)).all fun c => decide (0 < c.length)) &&
        sameGenes (p ++ q).flatten (s ++ t).flatten) &&
    (z.2.2.all fun r => sameChroms r.2.2.2.2.2.1 r.2.2.2.2.1 &&
      sameChroms r.2.2.2.2.2.2 r.2.2.2.1) &&
    ((endpoint i.1 :: rs).zip (rs ++ [endpoint i.2.1])).all fun p =>
      sameChroms (after p.1) (before p.2)

private theorem check_iff (i : SyntenicDistanceInstance) (c : Cert) :
    check (i, c) = true ↔ accept i c := by
  have zip {A : Type} (R : A → A → Prop) (l m : List A) :
      List.Forall₂ R l m ↔ l.length = m.length ∧ ∀ p ∈ l.zip m, R p.1 p.2 := by
    simp only [List.forall₂_iff_zip, Prod.forall]
  simp only [check, sameChroms, sameGenes, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    decide_eq_true_eq, List.length_pos_iff, accept, WellFormed, MoveOK, SwapOK, linked_iff, Sim,
    zip, List.length_cons, List.length_append, List.length_nil, Nat.zero_add, true_and, eq_self,
    Finset.Subset.antisymm_iff, Finset.subset_iff, List.mem_toFinset, and_assoc]

attribute [local fun_prop] PolyRaw PolyRaw.id PolyRaw.comp PolyRaw.const PolyRaw.pair PolyRaw.cons
  PolyRaw.append PolyRaw.fst PolyRaw.snd PolyRaw.zip PolyRaw.flatten PolyRaw.length PolyRaw.listMap
  PolyRaw.le PolyRaw.lt PolyRaw.eqNat PolyRaw.listPairwise

private theorem checkPoly : PolyRaw check := by
  have band : PolyRaw (fun p : Bool × Bool => p.1 && p.2) := .boolOp Bool.and .fst .snd
  have bor : PolyRaw (fun p : Bool × Bool => p.1 || p.2) := .boolOp Bool.or .fst .snd
  have neg : PolyRaw (fun b : Bool => !b) := .of_bool (isPolyTime_fun_not isPolyTime_fun_id)
  have distinct (l : List ℕ) : decide l.Nodup =
      decide (l.Pairwise fun x y => (!decide (x = y)) = true) := by
    simp [List.nodup_iff_pairwise_ne]
  -- Map the predicate over the list, then test the resulting bits with `isPolyTime_all`.
  let every := fun bs : List Bool => bs.all id
  have he : PolyRaw every := .of_bits
    (isPolyTime_all (p := fun _ b => b) isPolyTime_fun_id isPolyTime_prod_snd)
  have all {α : Type} (l : List α) (p : α → Bool) : l.all p = every (l.map p) := by
    simp [every, List.all_map]
  have mem (x : ℕ) (l : List ℕ) : decide (x ∈ l) = l.any (fun y => decide (y = x)) := by
    rw [Bool.eq_iff_iff]
    simp
  unfold check sameChroms sameGenes endpoint before after
  simp only [distinct, mem, List.any_eq_not_all_not, all]
  fun_prop

-- Keep the executable check on raw pairs for the certificate examples.
private def certCheck (x w : List Bool) : Bool :=
  (bitDecode (α := Cert) w).any fun c =>
    (bitDecode (α := SyntenicDistanceInstance) x).any fun i => check (i, c)

private theorem certCheck_iff {x w : List Bool} : certCheck x w = true ↔
    ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ accept i c := by
  cases hx : bitDecode (α := SyntenicDistanceInstance) x <;>
    cases hw : bitDecode (α := Cert) w <;> simp [certCheck, hx, hw, check_iff]

/-! ### Short certificates -/

private theorem chrom_len {U : Finset ℕ} {B : ℕ} (hB : ∀ a ∈ U, a.size ≤ B) {c : List ℕ}
    (hc : c.Nodup) (hU : ∀ a ∈ c, a ∈ U) : (bitEncode c).length ≤ U.card * (2 * B + 1) := by
  refine (list_nat_encode_length_le c B (fun a ha => hB a (hU a ha))).trans
    (Nat.mul_le_mul_right _ ?_)
  rw [← List.toFinset_card_of_nodup hc]
  exact Finset.card_le_card fun a ha => hU a (List.mem_toFinset.mp ha)

private theorem small_len {U : Finset ℕ} {B N : ℕ} (hB : ∀ a ∈ U, a.size ≤ B) {L : Chroms}
    (h : Small U N L) : (bitEncode L).length ≤ N * (2 * (U.card * (2 * B + 1)) + 1) :=
  (PolyRaw.length_encode_list_le L _ fun c hc => chrom_len hB (h.2 c hc).1 (h.2 c hc).2).trans
    (Nat.mul_le_mul_right _ h.1)

private theorem rec_len {U : Finset ℕ} {B N : ℕ} (hB : ∀ a ∈ U, a.size ≤ B) {r : Rec}
    (h : RecSmall U N r) :
    (bitEncode r).length ≤ 13 * (N * (2 * (U.card * (2 * B + 1)) + 1)) + 6 := by
  obtain ⟨a, b, c, p, q, s, t⟩ := r
  obtain ⟨ha, hb, hc, hp, hq, hs, ht⟩ := h
  have := small_len hB ha
  have := small_len hB hb
  have := small_len hB hc
  have := small_len hB hp
  have := small_len hB hq
  have := small_len hB hs
  have := small_len hB ht
  simp only [PolyRaw.length_encode_prod]
  dsimp only at *
  generalize N * (2 * (U.card * (2 * B + 1)) + 1) = K at *
  omega

-- For a yes-instance encoded in `n` bits, `complete` uses at most `2n` moves and `n` swaps.
private noncomputable def certBound : Polynomial ℕ :=
  let n := Polynomial.X
  let record := 13 * (3 * n * (2 * (n * (2 * n + 1)) + 1)) + 6
  2 * (2 * n * (2 * record + 1)) + 1 + n * (2 * record + 1)

private theorem complete {i : SyntenicDistanceInstance} (hw : WellFormed i)
    (hf : SyntenicDistanceFeasible i) :
    ∃ c : Cert, accept i c ∧ (bitEncode c).length ≤ certBound.eval (bitEncode i).length := by
  obtain ⟨m, hmK, hm, p⟩ := short_path hw hf
  set n := (bitEncode i).length
  have hlen := PolyRaw.length_encode_fst_le i
  have hG : i.1.length ≤ n := (PolyRaw.length_le_encode_list _).trans hlen
  have hH : i.2.1.length ≤ n := (PolyRaw.length_le_encode_list _).trans
    ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
  have hm' : m ≤ 2 * n := by rw [two_mul]; exact hm.trans (Nat.add_le_add hG hH)
  have hN : i.1.length + m ≤ 3 * n := by omega
  have hU : i.1.flatten.toFinset.card ≤ n := by
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_flatten]
    exact (sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h)
      (bitDecode_bitEncode i.1)).trans hlen
  have hB : ∀ a ∈ i.1.flatten.toFinset, a.size ≤ n := by
    intro a ha
    obtain ⟨c, hc, hac⟩ := List.mem_flatten.mp (List.mem_toFinset.mp ha)
    rw [← BinaryNatEncoding.length_bitEncode]
    exact (PolyRaw.length_encode_mem_le hac).trans ((PolyRaw.length_encode_mem_le hc).trans hlen)
  have h₁ : Small i.1.flatten.toFinset (i.1.length + m) i.1 :=
    ⟨by omega, fun c hc => ⟨(hw.2.2.1 c (List.mem_append_left _ hc)).2, fun a ha =>
      List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨c, hc, ha⟩)⟩⟩
  obtain ⟨ms, M, hl, hok, he, hg, hsm, hrs⟩ := build_moves p (sup_genome i.1) i.1 rfl h₁ le_rfl
  obtain ⟨ss, M', hl', hsok, he', hsim, hrs'⟩ := build_swaps i.2.1 [] M hg (by simpa using hsm)
  refine ⟨(ms, ss), ⟨hw, hl ▸ hmK, hok, hsok, linked_of_exact (Sim.refl _)
    (he.append (by simpa using he')) hsim⟩, ?_⟩
  have e₁ := PolyRaw.length_encode_list_le ms _ fun r hr => rec_len hB (hrs r hr)
  have e₂ := PolyRaw.length_encode_list_le ss _ fun r hr => rec_len hB (hrs' r hr)
  rw [hl] at e₁
  rw [hl'] at e₂
  rw [PolyRaw.length_encode_prod]
  refine (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 e₁) 1) e₂).trans ?_
  simp only [certBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  gcongr

/-- **SYNTENIC DISTANCE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem syntenicDistance_mem_NP :
    syntenicDistanceDec ∈ Cslib.Complexity.NP := by
  classical
  have hc := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have rc : PolyCanonical Rec := by repeat' first | exact hc | apply polyCanonical_prod
  have rd : PolyDecodable Rec := by repeat' first | exact hd | apply polyDecodable_prod
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ SyntenicDistanceFeasible i)
    (polyCanonical_prod hc (polyCanonical_prod hc polyCanonical_nat))
    (polyDecodable_prod hd (polyDecodable_prod hd polyDecodable_nat))
    (polyCanonical_prod (polyCanonical_list rc) (polyCanonical_list rc))
    (polyDecodable_prod (polyDecodable_list rd) (polyDecodable_list rd))
    (fun x => ?_) checkPoly (fun i c h => sound ((check_iff i c).mp h))
    certBound (fun i hg => ?_)
  · cases hx : bitDecode (α := SyntenicDistanceInstance) x <;> simp [syntenicDistanceDec, hx]
  · obtain ⟨c, ha, hl⟩ := complete hg.1 hg.2
    exact ⟨c, (check_iff i c).mpr ha, hl⟩

end MetaMathlibExt.Complexity.NPComplete.SyntenicDistance


