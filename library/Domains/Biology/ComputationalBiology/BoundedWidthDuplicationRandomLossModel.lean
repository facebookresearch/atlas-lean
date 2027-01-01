/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ENat.Basic
public import MathlibExt.Combinatorics.Enumerative.PermutationOneLineNotation
public import Domains.Biology.ComputationalBiology.WholeGenomeDuplicationRandomLoss

/-!
# Duplication–random loss steps of bounded width

A tandem duplication–random loss step of width `w` copies a window of `w` consecutive genes
immediately after itself and then deletes one copy of every duplicated gene: the window `W` becomes
the genes of `W` whose first copy survives, in their order in `W`, followed by the other genes of
`W`, in their order in `W` (`IsWindowStep`). Following M. Bouvel and D. Rossin, *A variant of the
tandem duplication–random loss model of genome rearrangement*, Theoretical Computer Science 410
(2009) (arXiv:0801.2524), a step costs `1` when its width is at most `K` and is forbidden
otherwise, for `K ∈ ℕ ∪ {∞}` (here `K : ℕ∞`).

This file sets up the model on lists, shows that the steps of unbounded width give the same genomes
as the whole-genome steps of `WholeGenomeDuplicationRandomLoss.IsStep`, and proves that the
permutations obtainable in at most `p` steps of width at most `K` are closed under taking patterns
(the source's Section 2.1, for every `K`).
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.BoundedWidthDuplicationRandomLoss

open MetaMathlibExt
open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted (HasPattern)
open Domains.Biology.ComputationalBiology.WholeGenomeDuplicationRandomLoss (IsStep Obtainable)

variable {α β : Type*}

/-- **Duplication–random loss step of bounded width.** For $K \in \mathbb{N} \cup \{\infty\}$, the
genome $h$ is obtained from the genome $g$ by one tandem duplication–random loss step of width at
most $K$: a window $W$ of at most $K$ consecutive genes of $g$ is copied immediately after itself,
and one copy of each of its genes is deleted, so that $W$ is replaced by the genes whose first copy
survives, in their order in $W$, followed by the other genes of $W$, in their order in $W$.

Allowing any list of genes as a genome, and any $K$, is introduced here; the page's genomes are
permutations and its $K$ is at least $2$.

Source: as defined on the repository page `tandem-duplication-random-loss-with-bounded-width.md`
in the folder `permutation-classes-from-genome-rearrangement-operations/` of
`graph/roadmap/Biology/bioinformatics/genome-rearrangements/`, which credits [M. Bouvel and
D. Rossin, *A variant of the tandem duplication - random loss model of genome
rearrangement*][bouvel2008variant] (Section 2.1 (whole-genome theorem and its pattern class),
Section 2.2 (one-step basis $\{321,3142,2143\}\cup D$), Section 2.3 (finite basis of size bound
$(Kp+2)^2-2$), Section 3 (upper and lower bounds on the number of steps: Algorithm 2 and
Propositions 20 to 23)) (not read; unverified). -/
def IsWindowStep (K : ℕ∞) (g h : List α) : Prop :=
  ∃ (A W B : List α) (keep : α → Bool), g = A ++ W ++ B ∧ (W.length : ℕ∞) ≤ K ∧
    h = A ++ (W.filter keep ++ W.filter fun x => !keep x) ++ B

-- `Reach K k g h`: `k` steps of width at most `K` lead from `g` to `h`.
def Reach (K : ℕ∞) : ℕ → List α → List α → Prop
  | 0, g, h => g = h
  | k + 1, g, h => ∃ m, Reach K k g m ∧ IsWindowStep K m h

/-- **Genomes obtainable in $k$ steps of bounded width.** For genes numbered $0, \dots, n - 1$, the
genome $h$ is obtainable in $k$ steps of width at most $K$ when $k$ tandem duplication–random loss
steps of width at most $K$ lead from the identity genome $0\,1 \cdots (n - 1)$ to $h$. The page
numbers the genes $1, \dots, n$, and its class $\mathcal C(K, p)$ collects the permutations
obtainable in at most $p$ such steps.

Allowing every $K$ is introduced here; the page's $K$ is at least $2$.

Source: as defined on the repository page `tandem-duplication-random-loss-with-bounded-width.md`
in the folder `permutation-classes-from-genome-rearrangement-operations/` of
`graph/roadmap/Biology/bioinformatics/genome-rearrangements/`, which credits [M. Bouvel and
D. Rossin, *A variant of the tandem duplication - random loss model of genome
rearrangement*][bouvel2008variant] (Section 2.1 (whole-genome theorem and its pattern class),
Section 2.2 (one-step basis $\{321,3142,2143\}\cup D$), Section 2.3 (finite basis of size bound
$(Kp+2)^2-2$), Section 3 (upper and lower bounds on the number of steps: Algorithm 2 and
Propositions 20 to 23)) (not read; unverified). -/
def WidthObtainable (K : ℕ∞) (n k : ℕ) (h : List (Fin n)) : Prop :=
  Reach K k (List.finRange n) h

/-! ### Single steps -/

theorem IsWindowStep.perm {K : ℕ∞} {g h : List α} (hs : IsWindowStep K g h) : h.Perm g := by
  obtain ⟨A, W, B, keep, rfl, -, rfl⟩ := hs
  exact ((List.filter_append_perm keep W).append_left A).append_right B

theorem isWindowStep_refl (K : ℕ∞) (g : List α) : IsWindowStep K g g :=
  ⟨g, [], [], fun _ => true, by simp, by simp, by simp⟩

theorem IsWindowStep.mono {K K' : ℕ∞} (hK : K ≤ K') {g h : List α} (hs : IsWindowStep K g h) :
    IsWindowStep K' g h := by
  obtain ⟨A, W, B, keep, hg, hw, hh⟩ := hs
  exact ⟨A, W, B, keep, hg, hw.trans hK, hh⟩

theorem IsWindowStep.append_left {K : ℕ∞} {g h : List α} (hs : IsWindowStep K g h) (u : List α) :
    IsWindowStep K (u ++ g) (u ++ h) := by
  obtain ⟨A, W, B, keep, rfl, hw, rfl⟩ := hs
  exact ⟨u ++ A, W, B, keep, by simp, hw, by simp⟩

theorem IsWindowStep.append_right {K : ℕ∞} {g h : List α} (hs : IsWindowStep K g h)
    (u : List α) : IsWindowStep K (g ++ u) (h ++ u) := by
  obtain ⟨A, W, B, keep, rfl, hw, rfl⟩ := hs
  exact ⟨A, W, B ++ u, keep, by simp, hw, by simp⟩

theorem IsWindowStep.filter {K : ℕ∞} {g h : List α} (hs : IsWindowStep K g h) (p : α → Bool) :
    IsWindowStep K (g.filter p) (h.filter p) := by
  obtain ⟨A, W, B, keep, rfl, hw, rfl⟩ := hs
  refine ⟨A.filter p, W.filter p, B.filter p, keep, by simp, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast List.length_filter_le p W) hw
  · simp only [List.filter_append, List.filter_filter, Bool.and_comm]

theorem IsWindowStep.map {K : ℕ∞} {g h : List α} (hs : IsWindowStep K g h) (f : α → β)
    (hf : Set.InjOn f {x | x ∈ g}) : IsWindowStep K (g.map f) (h.map f) := by
  classical
  obtain ⟨A, W, B, keep, rfl, hw, rfl⟩ := hs
  let keep' : β → Bool := fun y => decide (∃ x ∈ W, f x = y ∧ keep x = true)
  have hk : ∀ x ∈ W, keep' (f x) = keep x := by
    intro x hx
    cases hkx : keep x
    · simp only [keep', decide_eq_false_iff_not, not_exists, not_and]
      intro x' hx' hfx hkx'
      have := hf (by simp [hx']) (by simp [hx]) hfx
      subst this
      simp [hkx] at hkx'
    · simpa [keep'] using ⟨x, hx, rfl, hkx⟩
  have h1 : W.filter (keep' ∘ f) = W.filter keep :=
    List.filter_congr fun x hx => by simp [hk x hx]
  have h2 : W.filter ((fun y => !keep' y) ∘ f) = W.filter fun x => !keep x :=
    List.filter_congr fun x hx => by simp [hk x hx]
  refine ⟨A.map f, W.map f, B.map f, keep', by simp, by simpa using hw, ?_⟩
  simp only [List.map_append, List.filter_map, h1, h2]

/-! ### Scenarios -/

theorem Reach.perm {K : ℕ∞} : ∀ {k : ℕ} {g h : List α}, Reach K k g h → h.Perm g
  | 0, _, _, rfl => List.Perm.refl _
  | _ + 1, _, _, ⟨_, hr, hs⟩ => hs.perm.trans hr.perm

theorem Reach.trans {K : ℕ∞} {a : ℕ} {g h : List α} (h₁ : Reach K a g h) :
    ∀ {b : ℕ} {i : List α}, Reach K b h i → Reach K (a + b) g i
  | 0, _, rfl => h₁
  | _ + 1, _, ⟨m, hr, hs⟩ => ⟨m, h₁.trans hr, hs⟩

theorem reach_one {K : ℕ∞} {g h : List α} (hs : IsWindowStep K g h) : Reach K 1 g h :=
  ⟨g, rfl, hs⟩

theorem Reach.mono_steps {K : ℕ∞} {a b : ℕ} {g h : List α} (hr : Reach K a g h) (hab : a ≤ b) :
    Reach K b g h := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction c with
  | zero => exact hr
  | succ c ih => exact ⟨h, ih (by omega), isWindowStep_refl K h⟩

theorem Reach.mono {K K' : ℕ∞} (hK : K ≤ K') : ∀ {k : ℕ} {g h : List α}, Reach K k g h →
    Reach K' k g h
  | 0, _, _, hr => hr
  | _ + 1, _, _, ⟨m, hr, hs⟩ => ⟨m, hr.mono hK, hs.mono hK⟩

theorem Reach.append_left {K : ℕ∞} (u : List α) : ∀ {k : ℕ} {g h : List α}, Reach K k g h →
    Reach K k (u ++ g) (u ++ h)
  | 0, _, _, rfl => rfl
  | _ + 1, _, _, ⟨m, hr, hs⟩ => ⟨u ++ m, hr.append_left u, hs.append_left u⟩

theorem Reach.append_right {K : ℕ∞} (u : List α) : ∀ {k : ℕ} {g h : List α}, Reach K k g h →
    Reach K k (g ++ u) (h ++ u)
  | 0, _, _, rfl => rfl
  | _ + 1, _, _, ⟨m, hr, hs⟩ => ⟨m ++ u, hr.append_right u, hs.append_right u⟩

theorem Reach.filter {K : ℕ∞} (p : α → Bool) : ∀ {k : ℕ} {g h : List α}, Reach K k g h →
    Reach K k (g.filter p) (h.filter p)
  | 0, _, _, rfl => rfl
  | _ + 1, _, _, ⟨m, hr, hs⟩ => ⟨m.filter p, hr.filter p, hs.filter p⟩

theorem Reach.map {K : ℕ∞} (f : α → β) : ∀ {k : ℕ} {g h : List α}, Set.InjOn f {x | x ∈ g} →
    Reach K k g h → Reach K k (g.map f) (h.map f)
  | 0, _, _, _, rfl => rfl
  | _ + 1, _, _, hf, ⟨m, hr, hs⟩ =>
    ⟨m.map f, hr.map f hf, hs.map f fun x hx y hy hxy =>
      hf (by simpa using hr.perm.subset hx) (by simpa using hr.perm.subset hy) hxy⟩

/-! ### Unbounded width: whole-genome steps -/

theorem isWindowStep_of_isStep {K : ℕ∞} {g h : List α} (hK : (g.length : ℕ∞) ≤ K)
    (hs : IsStep g h) : IsWindowStep K g h := by
  obtain ⟨keep, rfl⟩ := hs
  exact ⟨[], g, [], keep, by simp, hK, by simp⟩

theorem isStep_of_isWindowStep {K : ℕ∞} {g h : List α} (hg : g.Nodup)
    (hs : IsWindowStep K g h) : IsStep g h := by
  classical
  obtain ⟨A, W, B, keep, rfl, -, rfl⟩ := hs
  have hd := hg
  rw [List.nodup_append, List.nodup_append] at hd
  obtain ⟨⟨-, -, hAW⟩, -, hAWB⟩ := hd
  have hA : ∀ x ∈ A, x ∉ W ∧ x ∉ B := fun x hx =>
    ⟨fun hw => hAW x hx x hw rfl, fun hb => hAWB x (by simp [hx]) x hb rfl⟩
  have hW : ∀ x ∈ W, x ∉ A ∧ x ∉ B := fun x hx =>
    ⟨fun ha => hAW x ha x hx rfl, fun hb => hAWB x (by simp [hx]) x hb rfl⟩
  have hB : ∀ x ∈ B, x ∉ A ∧ x ∉ W := fun x hx =>
    ⟨fun ha => hAWB x (by simp [ha]) x hx rfl, fun hw => hAWB x (by simp [hw]) x hx rfl⟩
  let keep' : α → Bool := fun x => decide (x ∈ A) || (decide (x ∈ W) && keep x)
  have a1 : A.filter keep' = A := List.filter_eq_self.2 fun x hx => by simp [keep', hx]
  have w1 : W.filter keep' = W.filter keep :=
    List.filter_congr fun x hx => by simp [keep', (hW x hx).1, hx]
  have b1 : B.filter keep' = [] :=
    List.filter_eq_nil_iff.2 fun x hx => by simp [keep', (hB x hx).1, (hB x hx).2]
  have a2 : A.filter (fun x => !keep' x) = [] :=
    List.filter_eq_nil_iff.2 fun x hx => by simp [keep', hx]
  have w2 : W.filter (fun x => !keep' x) = W.filter fun x => !keep x :=
    List.filter_congr fun x hx => by simp [keep', (hW x hx).1, hx]
  have b2 : B.filter (fun x => !keep' x) = B :=
    List.filter_eq_self.2 fun x hx => by simp [keep', (hB x hx).1, (hB x hx).2]
  have e1 : (A ++ W ++ B).filter keep' = A ++ W.filter keep := by
    simp only [List.filter_append, a1, w1, b1, List.append_nil]
  have e2 : (A ++ W ++ B).filter (fun x => !keep' x) = W.filter (fun x => !keep x) ++ B := by
    simp only [List.filter_append, a2, w2, b2, List.nil_append]
  refine ⟨keep', ?_⟩
  rw [e1, e2]
  simp

theorem reach_top_iff_obtainable {n : ℕ} :
    ∀ {k : ℕ} {h : List (Fin n)}, Reach ⊤ k (List.finRange n) h ↔ Obtainable n k h
  | 0, h => ⟨fun hr => hr.symm, fun ho => ho.symm⟩
  | k + 1, h => by
    constructor
    · rintro ⟨m, hr, hs⟩
      exact ⟨m, reach_top_iff_obtainable.1 hr,
        isStep_of_isWindowStep (hr.perm.nodup_iff.2 (List.nodup_finRange n)) hs⟩
    · rintro ⟨m, ho, hs⟩
      exact ⟨m, reach_top_iff_obtainable.2 ho, isWindowStep_of_isStep le_top hs⟩

theorem widthObtainable_top_iff {n k : ℕ} {h : List (Fin n)} :
    WidthObtainable ⊤ n k h ↔ Obtainable n k h :=
  reach_top_iff_obtainable

theorem WidthObtainable.obtainable {K : ℕ∞} {n k : ℕ} {h : List (Fin n)}
    (ho : WidthObtainable K n k h) : Obtainable n k h :=
  widthObtainable_top_iff.1 (Reach.mono le_top ho)

/-! ### Closure under patterns -/

theorem exists_widthObtainable_of_hasPattern {K : ℕ∞} {n m p : ℕ} {σ : Equiv.Perm (Fin n)}
    {π : Equiv.Perm (Fin m)} (hσ : ∃ k ≤ p, WidthObtainable K n k (List.ofFn σ))
    (hπ : HasPattern σ π) : ∃ k ≤ p, WidthObtainable K m k (List.ofFn π) := by
  classical
  obtain ⟨k, hk, hr⟩ := hσ
  refine ⟨k, hk, ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : List.ofFn π = List.finRange 0 := by simp
    rw [WidthObtainable, h0]
    exact Reach.mono_steps (show Reach K 0 (List.finRange 0) (List.finRange 0) from rfl)
      (Nat.zero_le k)
  obtain ⟨e, he, hi⟩ := hπ
  have hem : StrictMono e := fun i j h => he i j h
  let f : Fin m → Fin n := fun v => σ (e (π.symm v))
  have hfπ : ∀ i, f (π i) = σ (e i) := fun i => by simp [f]
  have hf : StrictMono f := by
    intro v w hvw
    have h := (hi (π.symm v) (π.symm w)).2 (by simpa using hvw)
    simpa [f] using h
  have hrange : ∀ x, σ x ∈ Set.range f ↔ x ∈ Set.range e := by
    intro x
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨π.symm v, σ.injective (by simpa [f] using hv)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨π i, hfπ i⟩
  have h1 : (List.finRange n).filter (fun x => decide (x ∈ Set.range f)) =
      (List.finRange m).map f := filter_mem_range_finRange f hf
  have h2 : (List.ofFn σ).filter (fun x => decide (x ∈ Set.range f)) =
      (List.ofFn π).map f := by
    rw [List.ofFn_eq_map, List.filter_map]
    have : (List.finRange n).filter ((fun x => decide (x ∈ Set.range f)) ∘ σ) =
        (List.finRange m).map e := by
      rw [← filter_mem_range_finRange e hem]
      exact List.filter_congr fun x _ => by
        simp only [Function.comp, decide_eq_decide]
        exact hrange x
    rw [this, List.map_map, List.ofFn_eq_map, List.map_map]
    exact List.map_congr_left fun i _ => (hfπ i).symm
  have hr' := hr.filter (fun x => decide (x ∈ Set.range f))
  rw [h1, h2] at hr'
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hl : Function.LeftInverse (Function.invFun f) f := Function.leftInverse_invFun hf.injective
  have hr'' := hr'.map (Function.invFun f) (fun x hx y hy hxy => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
    rw [hl a, hl b] at hxy
    rw [hxy])
  simp only [List.map_map, hl.comp_eq_id, List.map_id] at hr''
  exact hr''

end Domains.Biology.ComputationalBiology.BoundedWidthDuplicationRandomLoss
