/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SyntenicDistanceDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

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
-- sequence is short whatever `K` is. Every intermediate list has at most `|G₁|` plus the number
-- of moves chromosomes, each a list of distinct genes of `G₁`, and at most `|G₂|` swaps put the
-- chromosomes in the order of `G₂`.

namespace MetaMathlibExt.Complexity.NPComplete.SyntenicDistance

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.NPComplete.ClosureCertificatesRaw
  (natMemRaw natMemRaw_eq polyNatMemRaw)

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
      hs.sub (by simp) (by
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

/-! ### Decoding raw bit strings -/

private theorem decode_append {α : Type} [BitstringEncoding α] {x y : List Bool} {l m : List α}
    (hx : bitDecode x = some l) (hy : bitDecode y = some m) :
    bitDecode (x ++ y) = some (l ++ m) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at hx
  change (undelimitBlocks y).bind (List.mapM bitDecode) = some m at hy
  obtain ⟨bs, hb, hbl⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨cs, hc, hcm⟩ := Option.bind_eq_some_iff.mp hy
  rw [blocks_decode_sound hb, blocks_decode_sound hc, ← List.flatten_append, ← List.map_append]
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit, Option.bind_some]
  exact List.mapM_eq_some_iff_forall₂.mpr
    (List.rel_append (List.mapM_eq_some_iff_forall₂.mp hbl) (List.mapM_eq_some_iff_forall₂.mp hcm))

private theorem decode_cons {α : Type} [BitstringEncoding α] {p r : List Bool} {a : α}
    {t : List α} (hp : bitDecode p = some a) (hr : bitDecode r = some t) :
    bitDecode (delimit p ++ r) = some (a :: t) := by
  rw [decode_list_delimit, hp, hr]
  rfl

private theorem decode_single {α : Type} [BitstringEncoding α] {p : List Bool} {a : α}
    (hp : bitDecode p = some a) : bitDecode (α := List α) (delimit p) = some [a] := by
  have h := decode_cons (t := []) hp (r := []) rfl
  rwa [List.append_nil] at h

private theorem decode_pack {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {s t : List Bool} {a : α} {b : β} (ha : bitDecode s = some a) (hb : bitDecode t = some b) :
    bitDecode (delimit s ++ t) = some (a, b) := by
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  simp [ha, hb]

private theorem allF_iff {α : Type} [BitstringEncoding α] {P : List Bool → List Bool → Bool}
    {R : α → Prop} {c x : List Bool} {as : List α} (h : bitDecode (α := List α) x = some as)
    (hPR : ∀ b a, bitDecode (α := α) b = some a → (P c b = true ↔ R a)) :
    allF P c x = true ↔ ∀ a ∈ as, R a := by
  classical
  rw [allF_decode h (Q := fun a => decide (R a)) fun b a hb => by
    rw [Bool.eq_iff_iff, hPR b a hb, decide_eq_true_eq]]
  simp

private theorem nonempty_iff {α : Type} [BitstringEncoding α] {x : List Bool} {l : List α}
    (h : bitDecode x = some l) : (!frameCountEq [] x) = true ↔ l ≠ [] := by
  rw [frameCountEq_decode h, (decodeNat_eq_zero_iff []).mpr rfl]
  simp

private theorem one_iff {α : Type} [BitstringEncoding α] {x : List Bool} {l : List α}
    (h : bitDecode x = some l) : frameCountEq (encodeNat 1) x = true ↔ l.length = 1 := by
  rw [frameCountEq_decode h, decode_encodeNat]
  simp

private theorem le_one_iff {α : Type} [BitstringEncoding α] {x : List Bool} {l : List α}
    (h : bitDecode x = some l) : (!frameLt (encodeNat 1) x) = true ↔ l.length ≤ 1 := by
  rw [frameLt_decode h, decode_encodeNat]
  simp

/-! ### Tests on genes and chromosomes -/

/-- Every gene of the raw list `c` occurs in the raw list `d`. -/
private def subRaw (c d : List Bool) : Bool := allF (fun d a => natMemRaw d a) d c

private theorem subRaw_iff {c d : List Bool} {l m : List ℕ} (hc : bitDecode c = some l)
    (hd : bitDecode d = some m) : subRaw c d = true ↔ ∀ a ∈ l, a ∈ m := by
  rw [subRaw, allF_decode hc (Q := fun a => m.contains a) fun b a hb => by
    rw [natMemRaw_eq hd, (Option.some.inj hb : decodeNat b = a)]]
  simp

private theorem polySubRaw {c d : List Bool → List Bool} (hc : IsPolyTime c)
    (hd : IsPolyTime d) : IsPolyTime fun s => subRaw (c s) (d s) :=
  polyAllF (P := fun d a => natMemRaw d a) (polyNatMemRaw polyFirstFrame polyAfterFrame) hd hc

private theorem toFinset_eq_iff {l m : List ℕ} :
    l.toFinset = m.toFinset ↔ (∀ a ∈ l, a ∈ m) ∧ ∀ a ∈ m, a ∈ l := by
  simp only [Finset.ext_iff, List.mem_toFinset]
  exact ⟨fun h => ⟨fun a ha => (h a).mp ha, fun a ha => (h a).mpr ha⟩, fun h a => ⟨h.1 a, h.2 a⟩⟩

/-- `Sim` as a Boolean test on decoded lists. -/
private def simB (l m : Chroms) : Bool :=
  decide (l.length = m.length) && (l.zip m).all fun p => decide (p.1.toFinset = p.2.toFinset)

private theorem simB_iff {l m : Chroms} : simB l m = true ↔ Sim l m := by
  simp [simB, Sim, List.forall₂_iff_zip]

/-- Chromosome-wise set equality of two raw chromosome lists. -/
private def simRaw (L M : List Bool) : Bool := all2 (fun _ c d => subRaw c d && subRaw d c) [] L M

private theorem simRaw_eq {L M : List Bool} {l m : Chroms} (hL : bitDecode L = some l)
    (hM : bitDecode M = some m) : simRaw L M = simB l m := by
  have key (x y : List Bool) (a b : List ℕ) (ha : bitDecode x = some a)
      (hb : bitDecode y = some b) :
      (subRaw x y && subRaw y x) = decide (a.toFinset = b.toFinset) := by
    rw [Bool.eq_iff_iff, Bool.and_eq_true, subRaw_iff ha hb, subRaw_iff hb ha, decide_eq_true_eq,
      toFinset_eq_iff]
  rw [simRaw, all2_decode hL hM key]
  rfl

private theorem polySimRaw {L M : List Bool → List Bool} (hL : IsPolyTime L) (hM : IsPolyTime M) :
    IsPolyTime fun s => simRaw (L s) (M s) := by
  have h₁ := polyAfterFrame.comp polyFirstFrame
  have h₂ := polyAfterFrame.comp polyAfterFrame
  exact polyAll2 (P := fun _ c d => subRaw c d && subRaw d c)
    (combine Bool.and (polySubRaw h₁ h₂) (polySubRaw h₂ h₁)) (polyConst []) hL hM

/-- The raw gene `a` occurs in some chromosome of the raw list `Q`. -/
private def inSomeRaw (Q a : List Bool) : Bool := anyF (fun a d => natMemRaw d a) a Q

/-- Every gene of the raw chromosome list `P` occurs in some chromosome of `Q`. -/
private def coverRaw (P Q : List Bool) : Bool := allF (fun Q c => allF inSomeRaw Q c) Q P

private theorem coverRaw_iff {P Q : List Bool} {p q : Chroms} (hP : bitDecode P = some p)
    (hQ : bitDecode Q = some q) :
    coverRaw P Q = true ↔ p.flatten.toFinset ⊆ q.flatten.toFinset := by
  have hin (b : List Bool) (a : ℕ) (hb : bitDecode b = some a) :
      inSomeRaw Q b = true ↔ ∃ d ∈ q, a ∈ d := by
    rw [inSomeRaw, anyF_decode hQ (Q := fun d => d.contains a) fun e d he => by
      rw [natMemRaw_eq he, (Option.some.inj hb : decodeNat b = a)]]
    simp
  rw [coverRaw, allF_iff hP (R := fun c => ∀ a ∈ c, ∃ d ∈ q, a ∈ d) fun e c he =>
    allF_iff he fun b a hb => hin b a hb]
  simp only [Finset.subset_iff, List.mem_toFinset, List.mem_flatten]
  exact ⟨fun h a ⟨c, hc, ha⟩ => h c hc a ha, fun h c hc a ha => h ⟨c, hc, ha⟩⟩

private theorem polyInSomeRaw {Q a : List Bool → List Bool} (hQ : IsPolyTime Q)
    (ha : IsPolyTime a) : IsPolyTime fun s => inSomeRaw (Q s) (a s) :=
  polyAnyF (P := fun a d => natMemRaw d a) (polyNatMemRaw polyAfterFrame polyFirstFrame) ha hQ

private theorem polyCoverRaw {P Q : List Bool → List Bool} (hP : IsPolyTime P)
    (hQ : IsPolyTime Q) : IsPolyTime fun s => coverRaw (P s) (Q s) :=
  polyAllF (P := fun Q c => allF inSomeRaw Q c)
    (polyAllF (P := inSomeRaw) (polyInSomeRaw polyFirstFrame polyAfterFrame) polyFirstFrame
      polyAfterFrame) hQ hP

/-- A raw chromosome of the instance is nonempty and lists distinct genes. -/
private def chromRaw (_ c : List Bool) : Bool :=
  !frameCountEq [] c && (bitDecode (α := List ℕ) c).any fun l => decide l.Nodup

private theorem chromRaw_iff (u : List Bool) {c : List Bool} {l : List ℕ}
    (h : bitDecode c = some l) : chromRaw u c = true ↔ l ≠ [] ∧ l.Nodup := by
  rw [chromRaw, Bool.and_eq_true, nonempty_iff h, h]
  simp

/-- Well-formedness of an instance with raw genomes `G` and `H`. -/
private def wfRaw (G H : List Bool) : Bool :=
  !frameCountEq [] G && !frameCountEq [] H && allF chromRaw [] G && allF chromRaw [] H &&
    coverRaw G H && coverRaw H G

private theorem wfRaw_iff {G H : List Bool} {g h : Chroms} (hG : bitDecode G = some g)
    (hH : bitDecode H = some h) (k : ℕ) : wfRaw G H = true ↔ WellFormed (g, h, k) := by
  simp only [wfRaw, Bool.and_eq_true, nonempty_iff hG, nonempty_iff hH,
    allF_iff hG fun b c hb => chromRaw_iff [] hb, allF_iff hH fun b c hb => chromRaw_iff [] hb,
    coverRaw_iff hG hH, coverRaw_iff hH hG, WellFormed, List.forall_mem_append,
    Finset.Subset.antisymm_iff (s₁ := g.flatten.toFinset)]
  tauto

/-! ### Tests on records -/

private def rA (r : List Bool) : List Bool := firstFrame r
private def rB (r : List Bool) : List Bool := firstFrame (afterFrame r)
private def rC (r : List Bool) : List Bool := firstFrame (afterFrame (afterFrame r))
private def rP₁ (r : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (afterFrame r)))
private def rP₂ (r : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (afterFrame (afterFrame r))))
private def rQ₁ (r : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame r)))))
private def rQ₂ (r : List Bool) : List Bool :=
  afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame r)))))

private theorem rec_fields {r : List Bool} {v : Rec} (h : bitDecode r = some v) :
    bitDecode (rA r) = some v.1 ∧ bitDecode (rB r) = some v.2.1 ∧
      bitDecode (rC r) = some v.2.2.1 ∧ bitDecode (rP₁ r) = some v.2.2.2.1 ∧
      bitDecode (rP₂ r) = some v.2.2.2.2.1 ∧ bitDecode (rQ₁ r) = some v.2.2.2.2.2.1 ∧
      bitDecode (rQ₂ r) = some v.2.2.2.2.2.2 := by
  obtain ⟨a, b, c, p, q, s, t⟩ := v
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  obtain ⟨h₅, h₆⟩ := decode_pair_fields h₄
  obtain ⟨h₇, h₈⟩ := decode_pair_fields h₆
  obtain ⟨h₉, h₁₀⟩ := decode_pair_fields h₈
  obtain ⟨h₁₁, h₁₂⟩ := decode_pair_fields h₁₀
  exact ⟨h₁, h₃, h₅, h₇, h₉, h₁₁, h₁₂⟩

private theorem polyFields {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun s => rA (f s)) ∧ IsPolyTime (fun s => rB (f s)) ∧
      IsPolyTime (fun s => rC (f s)) ∧ IsPolyTime (fun s => rP₁ (f s)) ∧
      IsPolyTime (fun s => rP₂ (f s)) ∧ IsPolyTime (fun s => rQ₁ (f s)) ∧
      IsPolyTime (fun s => rQ₂ (f s)) := by
  have a₁ := hf.comp polyAfterFrame
  have a₂ := a₁.comp polyAfterFrame
  have a₃ := a₂.comp polyAfterFrame
  have a₄ := a₃.comp polyAfterFrame
  have a₅ := a₄.comp polyAfterFrame
  exact ⟨hf.comp polyFirstFrame, a₁.comp polyFirstFrame, a₂.comp polyFirstFrame,
    a₃.comp polyFirstFrame, a₄.comp polyFirstFrame, a₅.comp polyFirstFrame,
    a₅.comp polyAfterFrame⟩

private def beforeRaw (r : List Bool) : List Bool := rA r ++ rP₁ r ++ rB r ++ rP₂ r ++ rC r

private def afterRaw (r : List Bool) : List Bool := rA r ++ rQ₁ r ++ rB r ++ rQ₂ r ++ rC r

private theorem beforeRaw_decode {r : List Bool} {v : Rec} (h : bitDecode r = some v) :
    bitDecode (beforeRaw r) = some (before v) := by
  obtain ⟨a, b, c, p, q, -, -⟩ := rec_fields h
  exact decode_append (decode_append (decode_append (decode_append a p) b) q) c

private theorem afterRaw_decode {r : List Bool} {v : Rec} (h : bitDecode r = some v) :
    bitDecode (afterRaw r) = some (after v) := by
  obtain ⟨a, b, c, -, -, s, t⟩ := rec_fields h
  exact decode_append (decode_append (decode_append (decode_append a s) b) t) c

private theorem polyBeforeRaw {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => beforeRaw (f s) := by
  obtain ⟨a, b, c, p, q, -, -⟩ := polyFields hf
  exact polyAppend (polyAppend (polyAppend (polyAppend a p) b) q) c

private theorem polyAfterRaw {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => afterRaw (f s) := by
  obtain ⟨a, b, c, -, -, s, t⟩ := polyFields hf
  exact polyAppend (polyAppend (polyAppend (polyAppend a s) b) t) c

/-- The raw record is a move record. -/
private def moveRaw (r : List Bool) : Bool :=
  frameCountEq (encodeNat 1) (rP₁ r) && frameCountEq (encodeNat 1) (rQ₁ r) &&
    !frameLt (encodeNat 1) (rP₂ r) && !frameLt (encodeNat 1) (rQ₂ r) &&
    (!frameCountEq [] (rP₂ r) || !frameCountEq [] (rQ₂ r)) &&
    allF (fun _ c => !frameCountEq [] c) [] (rP₁ r ++ rP₂ r ++ (rQ₁ r ++ rQ₂ r)) &&
    coverRaw (rP₁ r ++ rP₂ r) (rQ₁ r ++ rQ₂ r) && coverRaw (rQ₁ r ++ rQ₂ r) (rP₁ r ++ rP₂ r)

private theorem moveRaw_iff {r : List Bool} {v : Rec} (h : bitDecode r = some v) :
    moveRaw r = true ↔ MoveOK v := by
  obtain ⟨-, -, -, p, q, s, t⟩ := rec_fields h
  have pq := decode_append p q
  have st := decode_append s t
  simp only [moveRaw, Bool.and_eq_true, Bool.or_eq_true, one_iff p, one_iff s, le_one_iff q,
    le_one_iff t, nonempty_iff q, nonempty_iff t,
    allF_iff (P := fun _ c => !frameCountEq [] c) (decode_append pq st) fun b c hb =>
      nonempty_iff hb, coverRaw_iff pq st, coverRaw_iff st pq, MoveOK,
    Finset.Subset.antisymm_iff (s₁ := (v.2.2.2.1 ++ v.2.2.2.2.1).flatten.toFinset)]
  tauto

private theorem polyMoveRaw {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => moveRaw (f s) := by
  obtain ⟨-, -, -, p, q, s, t⟩ := polyFields hf
  have one := polyConst (encodeNat 1)
  have nil := polyConst []
  have pq := polyAppend p q
  have st := polyAppend s t
  have ne : IsPolyTime fun s => (fun _ c => !frameCountEq [] c) (firstFrame s) (afterFrame s) :=
    polyNotB (polyFrameCountEq nil polyAfterFrame)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (polyFrameCountEq one p)
      (polyFrameCountEq one s)) (polyNotB (polyFrameLt one q))) (polyNotB (polyFrameLt one t)))
    (combine Bool.or (polyNotB (polyFrameCountEq nil q)) (polyNotB (polyFrameCountEq nil t))))
    (polyAllF ne nil (polyAppend pq st))) (polyCoverRaw pq st)) (polyCoverRaw st pq)

/-- The raw record is a swap record. -/
private def swapRaw (r : List Bool) : Bool := simRaw (rQ₁ r) (rP₂ r) && simRaw (rQ₂ r) (rP₁ r)

private theorem swapRaw_iff {r : List Bool} {v : Rec} (h : bitDecode r = some v) :
    swapRaw r = true ↔ SwapOK v := by
  obtain ⟨-, -, -, p, q, s, t⟩ := rec_fields h
  rw [swapRaw, Bool.and_eq_true, simRaw_eq s q, simRaw_eq t p, simB_iff, simB_iff]
  rfl

private theorem polySwapRaw {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => swapRaw (f s) := by
  obtain ⟨-, -, -, p, q, s, t⟩ := polyFields hf
  exact combine Bool.and (polySimRaw s q) (polySimRaw t p)

/-! ### The chain of records -/

/-- The end record `(G, [], [], [], [], [], [])`, whose lists before and after are `G`. -/
private def endRaw (G : List Bool) : List Bool :=
  delimit G ++
    bitEncode (([], [], [], [], [], []) : Chroms × Chroms × Chroms × Chroms × Chroms × Chroms)

private theorem endRaw_decode {G : List Bool} {g : Chroms} (h : bitDecode G = some g) :
    bitDecode (endRaw G) = some ((g, [], [], [], [], [], []) : Rec) :=
  decode_pack h (bitDecode_bitEncode _)

private def chainRaw (S R E : List Bool) : Bool :=
  all2 (fun _ d e => simRaw (afterRaw d) (beforeRaw e)) [] (delimit S ++ R) (R ++ delimit E)

private theorem chain_iff : ∀ (s : Rec) (rs : List Rec) (e : Rec),
    ((s :: rs).zip (rs ++ [e])).all (fun p => simB (after p.1) (before p.2)) = true ↔
      Linked (after s) rs (before e)
  | s, [], e => by simp [Linked, simB_iff]
  | s, r :: rs, e => by
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, chain_iff r rs e,
      simB_iff]
    rfl

private theorem chainRaw_iff {S R E : List Bool} {s e : Rec} {rs : List Rec}
    (hS : bitDecode S = some s) (hR : bitDecode R = some rs) (hE : bitDecode E = some e) :
    chainRaw S R E = true ↔ Linked (after s) rs (before e) := by
  have h₁ : bitDecode (delimit S ++ R) = some (s :: rs) := decode_cons hS hR
  have h₂ : bitDecode (R ++ delimit E) = some (rs ++ [e]) := decode_append hR (decode_single hE)
  rw [chainRaw, all2_decode (P := fun _ d e => simRaw (afterRaw d) (beforeRaw e)) h₁ h₂
    (Q := fun d e => simB (after d) (before e))
    fun x y a b ha hb => simRaw_eq (afterRaw_decode ha) (beforeRaw_decode hb)]
  have hl : decide ((s :: rs).length = (rs ++ [e]).length) = true := by simp
  rw [hl, Bool.true_and]
  exact chain_iff s rs e

/-! ### The verifier -/

private def body (x w : List Bool) : Bool :=
  wfRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    !frameLt (afterFrame (afterFrame x)) (firstFrame w) &&
    allF (fun _ r => moveRaw r) [] (firstFrame w) &&
    allF (fun _ r => swapRaw r) [] (afterFrame w) &&
    chainRaw (endRaw (firstFrame x)) (firstFrame w ++ afterFrame w)
      (endRaw (firstFrame (afterFrame x)))

private def certCheck (x w : List Bool) : Bool :=
  (bitDecode (α := SyntenicDistanceInstance) x).isSome && (bitDecode (α := Cert) w).isSome &&
    body x w

private theorem body_iff {x w : List Bool} {i : SyntenicDistanceInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : body x w = true ↔ accept i c := by
  obtain ⟨G, H, K⟩ := i
  obtain ⟨ms, ss⟩ := c
  obtain ⟨hG, hHK⟩ := decode_pair_fields hx
  obtain ⟨hH, hK⟩ := decode_pair_fields hHK
  obtain ⟨hms, hss⟩ := decode_pair_fields hw
  have hK' : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  have hb : before ((H, [], [], [], [], [], []) : Rec) = H := by simp [before]
  have ha : after ((G, [], [], [], [], [], []) : Rec) = G := by simp [after]
  rw [body, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    wfRaw_iff hG hH K, frameLt_decode hms, hK',
    allF_iff hms fun b r hr => moveRaw_iff hr, allF_iff hss fun b r hr => swapRaw_iff hr,
    chainRaw_iff (endRaw_decode hG) (decode_append hms hss) (endRaw_decode hH), ha, hb]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt, accept, and_assoc]

private theorem certCheck_iff {x w : List Bool} : certCheck x w = true ↔
    ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ accept i c := by
  rw [certCheck, Bool.and_eq_true, Bool.and_eq_true, Option.isSome_iff_exists,
    Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨⟨i, hi⟩, ⟨c, hc⟩⟩, hb⟩
    exact ⟨i, c, hi, hc, (body_iff hi hc).mp hb⟩
  · rintro ⟨i, c, hi, hc, ha⟩
    exact ⟨⟨⟨i, hi⟩, ⟨c, hc⟩⟩, (body_iff hi hc).mpr ha⟩

private theorem polyBody {X W : List Bool → List Bool} (hX : IsPolyTime X) (hW : IsPolyTime W) :
    IsPolyTime fun s => body (X s) (W s) := by
  have nil := polyConst []
  have hG := hX.comp polyFirstFrame
  have hH := (hX.comp polyAfterFrame).comp polyFirstFrame
  have hK := (hX.comp polyAfterFrame).comp polyAfterFrame
  have hms := hW.comp polyFirstFrame
  have hss := hW.comp polyAfterFrame
  have chrom : IsPolyTime fun s => chromRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB (polyFrameCountEq nil polyAfterFrame))
      (MetaMathlibExt.Complexity.NPComplete.BanksWinner.polyNodupNat polyAfterFrame)
  have wf : IsPolyTime fun s => wfRaw (firstFrame (X s)) (firstFrame (afterFrame (X s))) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNotB (polyFrameCountEq nil hG)) (polyNotB (polyFrameCountEq nil hH)))
      (polyAllF chrom nil hG)) (polyAllF chrom nil hH)) (polyCoverRaw hG hH)) (polyCoverRaw hH hG)
  have mv : IsPolyTime fun s => (fun _ r => moveRaw r) (firstFrame s) (afterFrame s) :=
    polyMoveRaw polyAfterFrame
  have sw : IsPolyTime fun s => (fun _ r => swapRaw r) (firstFrame s) (afterFrame s) :=
    polySwapRaw polyAfterFrame
  have link : IsPolyTime fun s => (fun _ d e => simRaw (afterRaw d) (beforeRaw e)) (firstFrame s)
      (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polySimRaw (polyAfterRaw (polyAfterFrame.comp polyFirstFrame))
      (polyBeforeRaw (polyAfterFrame.comp polyAfterFrame))
  have ends := polyConst (bitEncode
    (([], [], [], [], [], []) : Chroms × Chroms × Chroms × Chroms × Chroms × Chroms))
  have recs := polyAppend hms hss
  have chain := polyAll2 (P := fun _ d e => simRaw (afterRaw d) (beforeRaw e)) link nil
    (polyPack (polyPack hG ends) recs)
    (polyAppend recs ((polyPack hH ends).comp polyDelimit))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and wf
    (polyNotB (polyFrameLt hK hms))) (polyAllF mv nil hms)) (polyAllF sw nil hss)) chain

private theorem polyVerify : IsPolyTime fun q : List Bool × List Bool => certCheck q.1 q.2 := by
  have chroms : PolyDecodable Chroms := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have inst : PolyDecodable SyntenicDistanceInstance :=
    polyDecodable_prod chroms (polyDecodable_prod chroms polyDecodable_nat)
  have rc : PolyDecodable Rec := polyDecodable_prod chroms (polyDecodable_prod chroms
    (polyDecodable_prod chroms (polyDecodable_prod chroms (polyDecodable_prod chroms
      (polyDecodable_prod chroms chroms)))))
  have cert : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list rc)
    (polyDecodable_list rc)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ hX) (cert _ hW))
    (polyBody hX hW)) ?_
  rintro ⟨x, w⟩
  change certCheck (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)))
    (unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = certCheck x w
  rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode]

/-! ### Short certificates -/

open MetaMathlibExt.Complexity.NPComplete.MinimumEquivalentDigraph (length_encode_list_le)

private theorem pair_len {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (p : α × β) :
    (bitEncode p).length = 2 * (bitEncode p.1).length + 1 + (bitEncode p.2).length := by
  change (delimit (bitEncode p.1) ++ bitEncode p.2).length = _
  rw [List.length_append, length_delimit]

private theorem chrom_len {U : Finset ℕ} {B : ℕ} (hB : ∀ a ∈ U, a.size ≤ B) {c : List ℕ}
    (hc : c.Nodup) (hU : ∀ a ∈ c, a ∈ U) : (bitEncode c).length ≤ U.card * (2 * B + 1) := by
  refine (length_encode_list_le c B fun a ha => ?_).trans (Nat.mul_le_mul_right _ ?_)
  · rw [BinaryNatEncoding.length_bitEncode]
    exact hB a (hU a ha)
  · rw [← List.toFinset_card_of_nodup hc]
    exact Finset.card_le_card fun a ha => hU a (List.mem_toFinset.mp ha)

private theorem small_len {U : Finset ℕ} {B N : ℕ} (hB : ∀ a ∈ U, a.size ≤ B) {L : Chroms}
    (h : Small U N L) : (bitEncode L).length ≤ N * (2 * (U.card * (2 * B + 1)) + 1) :=
  (length_encode_list_le L _ fun c hc => chrom_len hB (h.2 c hc).1 (h.2 c hc).2).trans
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
  simp only [pair_len]
  dsimp only at *
  generalize N * (2 * (U.card * (2 * B + 1)) + 1) = K at *
  omega

private theorem nat_size_le {q : List Bool} {n : ℕ} (h : bitDecode q = some n) :
    n.size - 1 ≤ q.length := by
  have e : decodeNat q = n := Option.some.inj h
  have := MetaMathlibExt.Complexity.NPComplete.MinimumEquivalentDigraph.size_decodeNat_le q
  rw [e] at this
  omega

private theorem input_bounds {x : List Bool} {i : SyntenicDistanceInstance}
    (hx : bitDecode x = some i) : i.1.length ≤ x.length ∧ i.2.1.length ≤ x.length ∧
      i.1.flatten.toFinset.card ≤ x.length ∧ ∀ a ∈ i.1.flatten.toFinset, a.size ≤ x.length + 1 := by
  have hH := decoded_middle_list_length_le hx
  obtain ⟨G, H, K⟩ := i
  obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
  have hx' : p.length ≤ (delimit p ++ r).length := by simp; omega
  have hlen := decoded_list_length_le hp
  have hsum : (G.map List.length).sum ≤ p.length :=
    sum_le_of_decode List.length (fun _ _ hb => decoded_list_length_le hb) hp
  have hsize : (G.map fun c => (c.map fun n => n.size - 1).sum).sum ≤ p.length :=
    sum_le_of_decode _ (fun _ _ hb =>
      sum_le_of_decode (fun n => n.size - 1) (fun _ _ hq => nat_size_le hq) hb) hp
  refine ⟨hlen.trans hx', hH, ?_, ?_⟩
  · have := List.toFinset_card_le (G.flatten)
    rw [List.length_flatten] at this
    change G.flatten.toFinset.card ≤ _
    omega
  · intro a ha
    obtain ⟨c, hc, hac⟩ := List.mem_flatten.mp (List.mem_toFinset.mp ha)
    have h₁ : a.size - 1 ≤ (c.map fun n => n.size - 1).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := fun n => n.size - 1) hac)
    have h₂ : (c.map fun n => n.size - 1).sum ≤
        (G.map fun c => (c.map fun n => n.size - 1).sum).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := fun c => (c.map fun n => n.size - 1).sum) hc)
    omega

private theorem complete {x : List Bool} {i : SyntenicDistanceInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : SyntenicDistanceFeasible i) :
    ∃ c : Cert, accept i c ∧ (bitEncode c).length ≤ 3000 * (x.length + 1) ^ 4 := by
  obtain ⟨m, hmK, hm, p⟩ := short_path hw hf
  obtain ⟨hG, hH, hU, hB⟩ := input_bounds hx
  have h₁ : Small i.1.flatten.toFinset (i.1.length + m) i.1 :=
    ⟨by omega, fun c hc => ⟨(hw.2.2.1 c (List.mem_append_left _ hc)).2, fun a ha =>
      List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨c, hc, ha⟩)⟩⟩
  obtain ⟨ms, M, hl, hok, he, hg, hsm, hrs⟩ := build_moves p (sup_genome i.1) i.1 rfl h₁ le_rfl
  obtain ⟨ss, M', hl', hsok, he', hsim, hrs'⟩ := build_swaps i.2.1 [] M hg (by simpa using hsm)
  refine ⟨(ms, ss), ⟨hw, hl ▸ hmK, hok, hsok, linked_of_exact (Sim.refl _)
    (he.append (by simpa using he')) hsim⟩, ?_⟩
  have e₁ := length_encode_list_le ms _ fun r hr => rec_len hB (hrs r hr)
  have e₂ := length_encode_list_le ss _ fun r hr => rec_len hB (hrs' r hr)
  rw [hl] at e₁
  rw [hl'] at e₂
  rw [pair_len]
  set n := x.length
  have hN : i.1.length + m ≤ 3 * n := by omega
  have hm' : m ≤ 2 * n := by omega
  have hR : 13 * ((i.1.length + m) * (2 * (i.1.flatten.toFinset.card * (2 * (n + 1) + 1)) + 1))
      + 6 ≤ 13 * (3 * n * (2 * (n * (2 * (n + 1) + 1)) + 1)) + 6 := by
    gcongr
  generalize 13 * ((i.1.length + m) * (2 * (i.1.flatten.toFinset.card * (2 * (n + 1) + 1)) + 1))
    + 6 = R at e₁ e₂ hR
  calc 2 * (bitEncode ms).length + 1 + (bitEncode ss).length
      ≤ 2 * (m * (2 * R + 1)) + 1 + i.2.1.length * (2 * R + 1) := by omega
    _ ≤ 2 * (2 * n * (2 * (13 * (3 * n * (2 * (n * (2 * (n + 1) + 1)) + 1)) + 6) + 1)) + 1 +
        n * (2 * (13 * (3 * n * (2 * (n * (2 * (n + 1) + 1)) + 1)) + 6) + 1) := by gcongr
    _ ≤ 3000 * (n + 1) ^ 4 := by nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2), Nat.zero_le (n ^ 3)]

/-- **SYNTENIC DISTANCE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem syntenicDistance_mem_NP :
    syntenicDistanceDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 3000 * (Polynomial.X + 1) ^ 4, fun q => certCheck q.1 q.2, polyVerify,
    fun x => ?_⟩
  cases hx : bitDecode (α := SyntenicDistanceInstance) x with
  | none =>
    simp only [syntenicDistanceDec, hx, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro w _ h
    obtain ⟨i, c, hi, -, -⟩ := certCheck_iff.mp h
    rw [hx] at hi
    cases hi
  | some i =>
    simp only [syntenicDistanceDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := complete hx hw hf
      exact ⟨bitEncode c, by simpa using hl,
        certCheck_iff.mpr ⟨i, c, hx, bitDecode_bitEncode c, hc⟩⟩
    · rintro ⟨w, -, h⟩
      obtain ⟨i', c, hi, -, hc⟩ := certCheck_iff.mp h
      rw [hx] at hi
      cases hi
      exact sound hc

end MetaMathlibExt.Complexity.NPComplete.SyntenicDistance


