/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Assembly.CompactedDeBruijn
public import CSLibExt.Bioinformatics.Assembly.Omnitig
public import CSLibExt.Bioinformatics.Assembly.SuffixPrefixMatch
public import Mathlib.Data.List.Rotate
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Find

/-!
# Coverage-preserving de Bruijn and overlap graphs

Jain asks which assembly graphs built from an error-free set of reads can spell every circular
string that the reads cover well enough, and proves that de Bruijn graphs and overlap graphs can.
A circular string is a list `z` over a type `α` (for DNA, the alphabet `{A, C, G, T}`), read
cyclically: `OccursAt z x s` says that the list `x` is the substring of `z` that starts at position
`s` and runs on through `z z z ⋯` for `|x|` letters. Positions start at `0`, where the source starts
at `1`. Reads are an indexed family `R : ι → List α`, the source's indexed multiset. For coverage
parameters `l₂ < l₁`, `z` is sufficiently covered (`SufficientlyCovered R l₁ l₂ z`) when each of its
`|z|` intervals of `l₁ - l₂` consecutive positions contains a position at which a read of length at
least `l₁` occurs, and `candidates R l₁ l₂ φ` is the set `C(R, l₁, l₂, φ)` of the nonempty
sufficiently covered strings of length at most `φ`.

An assembly graph `G(V, E, σ, w)` (`AssemblyGraph`) is a directed multigraph
(`Omnitig.Multigraph`) whose vertices carry string labels `σ` and whose arcs carry weights `w`. A
list of arcs spells the string `spelling G w`: for each arc `e` in turn, the first `w(e)` letters of
the label of its source. `G` spells a circular string `z` (`Spells G z`) when the string spelled
along some closed walk (`IsClosedWalk`) is a rotation of `z`, and `G` is coverage-preserving
(`IsCoveragePreserving G R l₁ l₂ φ`) when it spells every string of `C(R, l₁, l₂, φ)`.

The node-centric de Bruijn graph `B_k(R)` (`deBruijnGraph`) has the `k`-mers of the reads as
vertices, labelled by themselves, and the edges of the base `CompactedDeBruijn.deBruijnAdj`, all of
weight `1`. The overlap multigraph `O_k(R)` (`overlapGraph`) has the read indices as vertices,
labelled by the reads, and one arc `(i, j, ℓ)` of weight `|R i| - ℓ` for each suffix–prefix match
(`SuffixPrefixMatch.IsSPM`) of length `ℓ ≥ k` from `R i` to `R j`.

## Main results

* `isCoveragePreserving_deBruijnGraph` (Theorem 1): for `l₂ < l₁` and `1 ≤ k ≤ l₂ + 1`, `B_k(R)`
  is coverage-preserving.
* `isCoveragePreserving_overlapGraph` (Theorem 2): for `1 ≤ l₂ < l₁` and `k ≤ l₂`, `O_k(R)` is
  coverage-preserving.
* `spells_deBruijnGraph_of_forall_occursAt`: for `1 ≤ k`, `B_k(R)` spells every nonempty circular
  string whose `k`-mers starting at the positions `0, …, |z| - 1` are all `k`-mers of reads.
* `not_spells_deBruijnGraph_zero`: `B_0(R)` spells no nonempty string, which is why Theorem 1
  assumes `1 ≤ k`.

## Proof of Theorem 2

For each position `i` the proof picks one occurrence of a read of length at least `l₁` that starts
at a position `s` with `i ≤ s < i + l₁ - l₂`, the same for all `i` with the same remainder modulo
`|z|` up to a shift by a multiple of `|z|`. It starts from a longest read among these choices and
moves on, from an occurrence that ends just before position `e`, to the occurrence chosen for
`e + 1 - l₁`; consecutive occurrences then overlap in at least `l₂` letters, and both their starts
and their ends increase. When the start reaches or passes the first start plus `|z|`, the walk
returns to the first read: as no chosen read is longer than the first one, this last overlap is
again a suffix–prefix match. The reads met on the way form a closed walk of `O_{l₂}(R)` that spells
a rotation of `z`. The source instead selects the subsequence `T₁, …, T_p` of the intervals
`A₁, …, A_{|z|}` (Lemmas 1–4).

## Implementation notes

* Every arc of `O_k(R)` is a suffix–prefix match of length at least `max k 1`, as `IsSPM` asks for
  `1 ≤ ℓ`; Theorem 2 assumes `1 ≤ l₂`, as the page does (`l₁ > l₂ ≥ 1`).
* The vertex set of `B_k(R)` is the `Finset` `readKmers R k`, so the de Bruijn statements take a
  finite index type `ι`.
* The cutoff `φ` only bounds the candidates; both theorems hold for every `φ`.
* The source's observation that string graphs need not be coverage-preserving and its
  sparsification of overlap graphs (Section 4, Lemmas 5–8) are not covered here.

## References

* C. Jain, *Coverage-preserving sparsification of overlap graphs for long-read assembly*,
  Bioinformatics 39(3) (2023), btad124, Sections 2 and 3.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.CoveragePreservingAssemblyGraphs

open Cslib.Bioinformatics.Assembly

/-! ### Assembly graphs and the circular strings they spell -/

/-- **Assembly graph `G(V, E, σ, w)`.** A directed multigraph with vertex type `V` and arc type
`E` (`Omnitig.Multigraph`, with the source `src e` and the target `tgt e` of each arc), together
with a string label `label v = σ(v)` over `α` for each vertex and a weight `weight e = w(e)` for
each arc. In the source an arc stands for a suffix–prefix overlap of the labels of its ends and its
weight is the length of the prefix of the label of its source that is not in the overlap; the
structure itself puts no condition on labels or weights.

Source: C. Jain, "Coverage-preserving sparsification of overlap graphs for long-read assembly",
Bioinformatics 39(3) (2023), btad124, Section 2.2. -/
structure AssemblyGraph (α V E : Type*) extends Omnitig.Multigraph V E where
  /-- The string label `σ(v)` of a vertex `v`. -/
  label : V → List α
  /-- The weight `w(e)` of an arc `e`. -/
  weight : E → ℕ

variable {α ι V E : Type*}

/-- **Closed walk of an assembly graph.** A nonempty list of arcs `e₀, …, e_{p-1}` in which each
arc ends where the next one starts (`Omnitig.IsWalk`) and the last arc ends where the first one
starts.

Source: C. Jain, "Coverage-preserving sparsification of overlap graphs for long-read assembly",
Bioinformatics 39(3) (2023), btad124, Section 2.2. -/
def IsClosedWalk (G : AssemblyGraph α V E) (w : List E) : Prop :=
  w ≠ [] ∧ Omnitig.IsWalk G.toMultigraph w ∧ ∀ a ∈ w.getLast?, ∀ b ∈ w.head?, G.tgt a = G.src b

/-- **String spelled along a list of arcs.** For arcs `e₀, …, e_{p-1}`, the concatenation, in this
order, of the first `w(eᵢ)` letters of the labels `σ(src eᵢ)` (the whole label when it has fewer
letters).

Source: C. Jain, "Coverage-preserving sparsification of overlap graphs for long-read assembly",
Bioinformatics 39(3) (2023), btad124, Section 2.2. -/
def spelling (G : AssemblyGraph α V E) (w : List E) : List α :=
  w.flatMap fun e => (G.label (G.src e)).take (G.weight e)

/-- **Assembly graph spelling a circular string.** `G` spells the circular string `z` when the
string spelled along some closed walk of `G` is a rotation of `z` (`List.IsRotated`): a circular
string is the same as each of its rotations.

Source: C. Jain, "Coverage-preserving sparsification of overlap graphs for long-read assembly",
Bioinformatics 39(3) (2023), btad124, Sections 2.2 and 2.3. -/
def Spells (G : AssemblyGraph α V E) (z : List α) : Prop :=
  ∃ w, IsClosedWalk G w ∧ spelling G w ~r z

/-- **Occurrence of a string in a circular string.** `OccursAt z x s`: the list `x` is the
substring of the circular string `z` that starts at position `s` (positions start at `0`) and runs
on through `z z z ⋯`, that is, `x[t] = z[(s + t) mod |z|]` for every `t < |x|`. It may be longer
than `z`.

Source: C. Jain, "Coverage-preserving sparsification of overlap graphs for long-read assembly",
Bioinformatics 39(3) (2023), btad124, Section 2.1 (the substrings `z[i : j]` of a circular string,
with `j` possibly beyond `|z|`). -/
def OccursAt (z x : List α) (s : ℕ) : Prop :=
  ∀ (t : ℕ) (ht : t < x.length), z[(s + t) % z.length]? = some x[t]

/-- **Sufficient coverage of a circular string.** For coverage parameters `l₁` and `l₂`, each of
the `|z|` intervals `i, i + 1, …, i + l₁ - l₂ - 1` of positions of `z` (`i < |z|`, positions read
modulo `|z|`) contains a position `s` at which a read `R j` of length at least `l₁` occurs. The
source assumes `l₁ > l₂`.

Source: C. Jain, "Coverage-preserving sparsification of overlap graphs for long-read assembly",
Bioinformatics 39(3) (2023), btad124, Section 2.3 (coverage assumption). -/
def SufficientlyCovered (R : ι → List α) (l₁ l₂ : ℕ) (z : List α) : Prop :=
  ∀ i < z.length, ∃ s ∈ Finset.Ico i (i + (l₁ - l₂)), ∃ j, l₁ ≤ (R j).length ∧ OccursAt z (R j) s

/-- **Candidate circular strings `C(R, l₁, l₂, φ)`.** The nonempty circular strings of length at
most `φ` that are sufficiently covered by the reads `R` for the coverage parameters `l₁` and `l₂`.

Source: C. Jain, "Coverage-preserving sparsification of overlap graphs for long-read assembly",
Bioinformatics 39(3) (2023), btad124, Section 2.3. -/
def candidates (R : ι → List α) (l₁ l₂ φ : ℕ) : Set (List α) :=
  {z | z ≠ [] ∧ z.length ≤ φ ∧ SufficientlyCovered R l₁ l₂ z}

/-- **Coverage-preserving assembly graph.** `G` spells every candidate circular string of
`C(R, l₁, l₂, φ)`.

Source: C. Jain, "Coverage-preserving sparsification of overlap graphs for long-read assembly",
Bioinformatics 39(3) (2023), btad124, Section 2.3, Definition. -/
def IsCoveragePreserving (G : AssemblyGraph α V E) (R : ι → List α) (l₁ l₂ φ : ℕ) : Prop :=
  ∀ z ∈ candidates R l₁ l₂ φ, Spells G z

/-! ### The de Bruijn graph and the overlap graph of a read set -/

/-- **`k`-mers of a read set.** The finite set of the `k`-mers of the reads: the windows of length
`k` of the reads `R i`, as listed by the base `DeBruijn.kmers`.

Source: C. Jain, "Coverage-preserving sparsification of overlap graphs for long-read assembly",
Bioinformatics 39(3) (2023), btad124, Section 2.2. -/
def readKmers [DecidableEq α] [Fintype ι] (R : ι → List α) (k : ℕ) : Finset (List α) :=
  Finset.univ.biUnion fun i => (DeBruijn.kmers k (R i)).toFinset

/-- **Node-centric de Bruijn graph `B_k(R)`.** The vertices are the `k`-mers of the reads
(`readKmers R k`), each labelled by itself. There is one arc from `u` to `v` exactly when
`CompactedDeBruijn.deBruijnAdj` holds, that is `u.tail = v.dropLast`: for `k`-mers, the last
`k - 1` letters of `u` are the first `k - 1` letters of `v`, `σ(u)[2 : k] = σ(v)[1 : k - 1]`. Every
arc has weight `1`.

Source: C. Jain, "Coverage-preserving sparsification of overlap graphs for long-read assembly",
Bioinformatics 39(3) (2023), btad124, Section 2.2. -/
def deBruijnGraph [DecidableEq α] [Fintype ι] (R : ι → List α) (k : ℕ) :
    AssemblyGraph α (readKmers R k)
      {e : readKmers R k × readKmers R k //
        CompactedDeBruijn.deBruijnAdj (readKmers R k) e.1 e.2} where
  src e := e.1.1
  tgt e := e.1.2
  label v := v.1
  weight _ := 1

/-- **Overlap multigraph `O_k(R)`.** The vertices are the read indices `i`, labelled by the reads
`R i`. There is one arc `(i, j, ℓ)` from `i` to `j` for each suffix–prefix match
`SuffixPrefixMatch.IsSPM` of length `ℓ ≥ k` from `R i` to `R j`, that is, for each `ℓ ≥ k` with
`1 ≤ ℓ < min |R i| |R j|` such that the last `ℓ` letters of `R i` are the first `ℓ` letters of
`R j`. The arc has weight `|R i| - ℓ`.

Source: C. Jain, "Coverage-preserving sparsification of overlap graphs for long-read assembly",
Bioinformatics 39(3) (2023), btad124, Section 2.2. -/
def overlapGraph (R : ι → List α) (k : ℕ) :
    AssemblyGraph α ι
      {a : ι × ι × ℕ // k ≤ a.2.2 ∧
        SuffixPrefixMatch.IsSPM (Set.range R) (R a.1) (R a.2.1) a.2.2} where
  src a := a.1.1
  tgt a := a.1.2.1
  label := R
  weight a := (R a.1.1).length - a.1.2.2

/-! ### Cyclic segments -/


section Segments

variable {z : List α} (hz : 0 < z.length)

/-- The length-`m` substring of the periodic string `z z z ⋯` starting at position `s`. -/
private def cseg (s m : ℕ) : List α :=
  List.ofFn fun t : Fin m => z[(s + t) % z.length]'(Nat.mod_lt _ hz)

private theorem length_cseg (s m : ℕ) : (cseg hz s m).length = m := List.length_ofFn

private theorem getElem_cseg (s m t : ℕ) (ht : t < (cseg hz s m).length) :
    (cseg hz s m)[t] = z[(s + t) % z.length]'(Nat.mod_lt _ hz) := by
  simp [cseg]

private theorem cseg_add (s a b : ℕ) :
    cseg hz s (a + b) = cseg hz s a ++ cseg hz (s + a) b := by
  apply List.ext_getElem
  · simp [length_cseg]
  · intro t h₁ h₂
    rw [getElem_cseg, List.getElem_append]
    split_ifs with h
    · rw [getElem_cseg]
    · rw [getElem_cseg]
      simp only [length_cseg] at h ⊢
      congr 2
      omega

private theorem cseg_take (s m a : ℕ) (ha : a ≤ m) :
    (cseg hz s m).take a = cseg hz s a := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [cseg_add, List.take_left' (length_cseg hz s a)]

private theorem cseg_drop (s m a : ℕ) (ha : a ≤ m) :
    (cseg hz s m).drop a = cseg hz (s + a) (m - a) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [cseg_add, List.drop_left' (length_cseg hz s a), Nat.add_sub_cancel_left]

private theorem cseg_add_mul (s m q : ℕ) : cseg hz (s + z.length * q) m = cseg hz s m := by
  apply List.ext_getElem
  · simp [length_cseg]
  · intro t h₁ h₂
    rw [getElem_cseg, getElem_cseg]
    congr 1
    rw [show s + z.length * q + t = s + t + z.length * q by omega, Nat.add_mul_mod_self_left]

private theorem cseg_isRotated (s : ℕ) : cseg hz s z.length ~r z := by
  have : cseg hz s z.length = z.rotate (s % z.length) := by
    apply List.ext_getElem
    · simp [length_cseg]
    · intro t h₁ h₂
      rw [getElem_cseg, List.getElem_rotate]
      congr 1
      rw [Nat.add_mod_mod, Nat.add_comm]
  rw [this]
  exact List.IsRotated.symm ⟨_, rfl⟩

private theorem eq_cseg_of_occursAt {x : List α} {s : ℕ} (h : OccursAt z x s) :
    x = cseg hz s x.length := by
  apply List.ext_getElem
  · simp [length_cseg]
  · intro t h₁ h₂
    rw [getElem_cseg]
    have := h t h₁
    rw [List.getElem?_eq_getElem (Nat.mod_lt _ hz)] at this
    exact (Option.some.inj this).symm

private theorem occursAt_cseg (s m : ℕ) : OccursAt z (cseg hz s m) s := by
  intro t ht
  rw [List.getElem?_eq_getElem (Nat.mod_lt _ hz), getElem_cseg]

private theorem flatten_eq_cseg : ∀ (l : List (List α)) (b : ℕ → ℕ),
    (∀ i < l.length, b i ≤ b (i + 1)) →
    (∀ (i : ℕ) (h : i < l.length), l[i] = cseg hz (b i) (b (i + 1) - b i)) →
    l.flatten = cseg hz (b 0) (b l.length - b 0) ∧ b 0 ≤ b l.length
  | [], b, _, _ => by simp [cseg]
  | x :: l, b, hb, hl => by
    obtain ⟨ih, hle⟩ : l.flatten = cseg hz (b 1) (b (l.length + 1) - b 1) ∧
        b 1 ≤ b (l.length + 1) :=
      flatten_eq_cseg l (fun i => b (i + 1))
        (fun i hi => hb (i + 1) (by simp; omega)) (fun i hi => hl (i + 1) (by simp; omega))
    have h₀ : b 0 ≤ b 1 := hb 0 (by simp)
    have hx : x = cseg hz (b 0) (b 1 - b 0) := hl 0 (by simp)
    simp only [List.flatten_cons, List.length_cons]
    refine ⟨?_, by omega⟩
    rw [ih, hx, show b (l.length + 1) - b 0 = (b 1 - b 0) + (b (l.length + 1) - b 1) by omega,
      cseg_add, show b 0 + (b 1 - b 0) = b 1 by omega]

end Segments

/-! ### Basic facts -/

/-- **Occurrences are circular subwalks.** A list `x` occurs at some position of the circular
string `z` exactly when it is a circular subwalk of `z` in the sense of the base
`Omnitig.IsCircularSubwalk`.

Source: C. Jain, "Coverage-preserving sparsification of overlap graphs for long-read assembly",
Bioinformatics 39(3) (2023), btad124, Section 2.1. -/
theorem isCircularSubwalk_iff_exists_occursAt (x z : List α) :
    Omnitig.IsCircularSubwalk x z ↔ ∃ s, OccursAt z x s := Iff.rfl

/-- **Circular coverings are closed walks through every arc.** A circular edge-covering walk of the
base `Omnitig.IsCircularCovering` is a closed walk that contains every arc.

Source: C. Jain, "Coverage-preserving sparsification of overlap graphs for long-read assembly",
Bioinformatics 39(3) (2023), btad124, Section 2.2 (closed walks). -/
theorem isCircularCovering_iff (G : AssemblyGraph α V E) (w : List E) :
    Omnitig.IsCircularCovering G.toMultigraph w ↔ IsClosedWalk G w ∧ ∀ e, e ∈ w := by
  simp only [Omnitig.IsCircularCovering, IsClosedWalk, and_assoc]

/-- **Membership in the `k`-mers of a read set.** A list is a `k`-mer of the reads exactly when it
has length `k` and is a substring (`List.IsInfix`) of some read.

Source: C. Jain, "Coverage-preserving sparsification of overlap graphs for long-read assembly",
Bioinformatics 39(3) (2023), btad124, Section 2.2. -/
theorem mem_readKmers [DecidableEq α] [Fintype ι] (R : ι → List α) (k : ℕ) (v : List α) :
    v ∈ readKmers R k ↔ v.length = k ∧ ∃ i, v <:+: R i := by
  simp only [readKmers, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
    DeBruijn.kmers, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, m, hm, rfl⟩
    refine ⟨?_, i, (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix⟩
    simp only [List.length_take, List.length_drop]
    omega
  · rintro ⟨hv, i, u, w, huw⟩
    refine ⟨i, u.length, ?_, ?_⟩
    · rw [← huw]
      simp only [List.length_append]
      omega
    · rw [← huw, List.append_assoc, List.drop_left, List.take_left' hv]

/-- **`B_0(R)` spells the empty string.** Every list of arcs of `B_0(R)` spells the empty string,
since every `0`-mer is the empty list.

Source: C. Jain, "Coverage-preserving sparsification of overlap graphs for long-read assembly",
Bioinformatics 39(3) (2023), btad124, Section 2.2. -/
theorem spelling_deBruijnGraph_zero [DecidableEq α] [Fintype ι] (R : ι → List α) (w) :
    spelling (deBruijnGraph R 0) w = [] := by
  rw [spelling, List.flatMap_eq_nil_iff]
  intro e _
  have h := ((mem_readKmers R 0 _).1 e.1.1.2).1
  simp [deBruijnGraph, List.length_eq_zero_iff.1 h]

/-- **`B_0(R)` spells no nonempty string.** This is why Theorem 1
(`isCoveragePreserving_deBruijnGraph`) assumes `1 ≤ k`.

Source: C. Jain, "Coverage-preserving sparsification of overlap graphs for long-read assembly",
Bioinformatics 39(3) (2023), btad124, Section 3, Theorem 1. -/
theorem not_spells_deBruijnGraph_zero [DecidableEq α] [Fintype ι] (R : ι → List α)
    {z : List α} (hz : z ≠ []) : ¬ Spells (deBruijnGraph R 0) z := by
  rintro ⟨w, -, hw⟩
  rw [spelling_deBruijnGraph_zero, List.isRotated_nil_iff'] at hw
  exact hz hw.symm

/-- An occurrence at `s` is an occurrence at `s + |z| q`. -/
private theorem occursAt_add_mul {z x : List α} {s : ℕ} (h : OccursAt z x s) (q : ℕ) :
    OccursAt z x (s + z.length * q) := by
  intro t ht
  rw [show s + z.length * q + t = s + t + z.length * q by omega, Nat.add_mul_mod_self_left]
  exact h t ht

/-- A prefix of a string occurring at `s` is the cyclic segment starting at `s`. -/
private theorem take_eq_cseg {z x : List α} (hz : 0 < z.length) {s a : ℕ} (h : OccursAt z x s)
    (ha : a ≤ x.length) : x.take a = cseg hz s a := by
  conv_lhs => rw [eq_cseg_of_occursAt hz h]
  exact cseg_take hz s _ a ha

/-- A suffix of length `ℓ` of a string `x` occurring at `s` is the cyclic segment starting at
`s + |x| - ℓ`. -/
private theorem rtake_eq_cseg {z x : List α} (hz : 0 < z.length) {s ℓ : ℕ} (h : OccursAt z x s)
    (hℓ : ℓ ≤ x.length) : x.rtake ℓ = cseg hz (s + x.length - ℓ) ℓ := by
  rw [List.rtake]
  conv_lhs => rw [eq_cseg_of_occursAt hz h]
  rw [length_cseg, cseg_drop hz _ _ _ (Nat.sub_le _ _)]
  congr 1 <;> omega

/-- The coverage condition holds for the intervals starting at all positions `i`, not only at the
positions `i < |z|`. -/
private theorem cover_all {R : ι → List α} {l₁ l₂ : ℕ} {z : List α} (hz : 0 < z.length)
    (h : SufficientlyCovered R l₁ l₂ z) (i : ℕ) :
    ∃ s, i ≤ s ∧ s < i + (l₁ - l₂) ∧ ∃ j, l₁ ≤ (R j).length ∧ OccursAt z (R j) s := by
  obtain ⟨s, hs, j, hj, hocc⟩ := h (i % z.length) (Nat.mod_lt _ hz)
  rw [Finset.mem_Ico] at hs
  have := Nat.mod_add_div i z.length
  exact ⟨s + z.length * (i / z.length), by omega, by omega, j, hj, occursAt_add_mul hocc _⟩

/-! ### de Bruijn graphs -/

/-- **For `1 ≤ k`, the de Bruijn graph spells a nonempty string whose `k`-mers are all read
`k`-mers.** For `1 ≤ k`, if at each position `i < |z|` of a nonempty circular string `z` some
`k`-mer of the reads occurs, then `B_k(R)` spells `z`.

Source: C. Jain, "Coverage-preserving sparsification of overlap graphs for long-read assembly",
Bioinformatics 39(3) (2023), btad124, Section 3, proof of Theorem 1. -/
theorem spells_deBruijnGraph_of_forall_occursAt [DecidableEq α] [Fintype ι] (R : ι → List α)
    {k : ℕ} (hk : 0 < k) {z : List α} (hz : z ≠ [])
    (h : ∀ i < z.length, ∃ v ∈ readKmers R k, OccursAt z v i) :
    Spells (deBruijnGraph R k) z := by
  have hz' : 0 < z.length := List.length_pos_iff.2 hz
  have hmem : ∀ t, cseg hz' t k ∈ readKmers R k := by
    intro t
    obtain ⟨v, hv, hocc⟩ := h (t % z.length) (Nat.mod_lt _ hz')
    have hvk := ((mem_readKmers R k v).1 hv).1
    have hv' := eq_cseg_of_occursAt hz' hocc
    rw [hvk] at hv'
    have key : cseg hz' t k = v := by
      rw [hv', ← cseg_add_mul hz' (t % z.length) k (t / z.length), Nat.mod_add_div]
    exact key ▸ hv
  let vert : ℕ → readKmers R k := fun t => ⟨cseg hz' t k, hmem t⟩
  have hadj : ∀ t, CompactedDeBruijn.deBruijnAdj (readKmers R k) (vert t) (vert (t + 1)) := by
    intro t
    refine ⟨hmem t, hmem (t + 1), ?_⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [DeBruijn.kmerEdge, vert]
    rw [← List.drop_one, cseg_drop hz' t (k' + 1) 1 (by omega), List.dropLast_eq_take,
      length_cseg, cseg_take hz' (t + 1) (k' + 1) _ (by omega)]
  let arc : ℕ → {e : readKmers R k × readKmers R k //
      CompactedDeBruijn.deBruijnAdj (readKmers R k) e.1 e.2} :=
    fun t => ⟨(vert t, vert (t + 1)), hadj t⟩
  refine ⟨List.ofFn fun t : Fin z.length => arc t, ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa [List.ofFn_eq_nil_iff] using hz'.ne'
  · rw [Omnitig.IsWalk, List.isChain_iff_getElem]
    intro i hi
    simp [arc, deBruijnGraph]
  · intro a ha b hb
    simp only [List.getLast?_eq_getElem?, List.head?_eq_getElem?, List.getElem?_ofFn,
      List.length_ofFn] at ha hb
    simp only [show z.length - 1 < z.length by omega, hz', ↓reduceDIte] at ha hb
    simp only [Option.mem_def, Option.some.injEq] at ha hb
    subst ha hb
    apply Subtype.ext
    simp only [deBruijnGraph, arc, vert, Nat.sub_add_cancel hz']
    have := cseg_add_mul hz' 0 k 1
    simpa using this
  · have hsp : spelling (deBruijnGraph R k) (List.ofFn fun t : Fin z.length => arc t) =
        (List.ofFn fun t : Fin z.length => cseg hz' t 1).flatten := by
      rw [spelling, List.flatMap_def, List.map_ofFn]
      congr 2
      funext t
      simp only [Function.comp, deBruijnGraph, arc, vert]
      exact cseg_take hz' t k 1 hk
    obtain ⟨hfl, -⟩ := flatten_eq_cseg hz' (List.ofFn fun t : Fin z.length => cseg hz' t 1) id
      (fun i _ => Nat.le_succ i) (fun i hi => by simp)
    rw [hsp, hfl]
    simpa using cseg_isRotated hz' 0

/-- **Theorem 1: for `l₂ < l₁` and `1 ≤ k ≤ l₂ + 1`, de Bruijn graphs are coverage-preserving.** For
coverage parameters `l₂ < l₁` and every `k` with `1 ≤ k ≤ l₂ + 1`, the de Bruijn graph `B_k(R)`
spells every string of `C(R, l₁, l₂, φ)`.

Source: C. Jain, "Coverage-preserving sparsification of overlap graphs for long-read assembly",
Bioinformatics 39(3) (2023), btad124, Section 3, Theorem 1. -/
theorem isCoveragePreserving_deBruijnGraph [DecidableEq α] [Fintype ι] (R : ι → List α)
    {l₁ l₂ k : ℕ} (φ : ℕ) (hl : l₂ < l₁) (hk : 0 < k) (hkl : k ≤ l₂ + 1) :
    IsCoveragePreserving (deBruijnGraph R k) R l₁ l₂ φ := by
  rintro z ⟨hz, -, hcov⟩
  have hz' : 0 < z.length := List.length_pos_iff.2 hz
  refine spells_deBruijnGraph_of_forall_occursAt R hk hz fun i _ =>
    ⟨cseg hz' i k, ?_, occursAt_cseg hz' i k⟩
  rw [mem_readKmers]
  refine ⟨length_cseg hz' i k, ?_⟩
  have hnd : l₁ - l₂ ≤ z.length * (l₁ - l₂) := Nat.le_mul_of_pos_left _ hz'
  obtain ⟨s, hs₁, hs₂, j, hj, hocc⟩ :=
    cover_all hz' hcov (i + z.length * (l₁ - l₂) + 1 - (l₁ - l₂))
  obtain ⟨a, ha⟩ : ∃ a, s + a = i + z.length * (l₁ - l₂) := ⟨_, Nat.add_sub_of_le (by omega)⟩
  have key : cseg hz' s (R j).length =
      cseg hz' s a ++ cseg hz' i k ++ cseg hz' (s + a + k) ((R j).length - a - k) := by
    rw [← cseg_add_mul hz' i k (l₁ - l₂), ← ha, ← cseg_add, Nat.add_assoc s a k, ← cseg_add]
    congr 1
    omega
  exact ⟨j, cseg hz' s a, cseg hz' (s + a + k) ((R j).length - a - k),
    by rw [← key, ← eq_cseg_of_occursAt hz' hocc]⟩

/-! ### Overlap graphs -/

/-- A chain of `p ≥ 1` read occurrences that goes once around `z`, with increasing starts and
ends and overlaps of at least `l₂ ≥ 1` letters, gives a closed walk of `O_k(R)`, `k ≤ l₂`, that
spells a rotation of `z`. -/
private theorem spells_overlapGraph_of_chain (R : ι → List α) {k l₂ : ℕ} (hl₂ : 0 < l₂)
    (hk : k ≤ l₂) {z : List α} (hz : 0 < z.length) {p : ℕ} (hp : 0 < p) (b : ℕ → ℕ)
    (j : ℕ → ι) (hbp : b p = b 0 + z.length) (hjp : j p = j 0)
    (hocc : ∀ t ≤ p, OccursAt z (R (j t)) (b t)) (hs : ∀ t < p, b t < b (t + 1))
    (he : ∀ t < p, b t + (R (j t)).length < b (t + 1) + (R (j (t + 1))).length)
    (hov : ∀ t < p, b (t + 1) + l₂ ≤ b t + (R (j t)).length) :
    Spells (overlapGraph R k) z := by
  have harc : ∀ t < p, k ≤ b t + (R (j t)).length - b (t + 1) ∧
      SuffixPrefixMatch.IsSPM (Set.range R) (R (j t)) (R (j (t + 1)))
        (b t + (R (j t)).length - b (t + 1)) := by
    intro t ht
    have h₁ := hs t ht
    have h₂ := he t ht
    have h₃ := hov t ht
    refine ⟨by omega, ⟨_, rfl⟩, ⟨_, rfl⟩, by omega, lt_min (by omega) (by omega), ?_⟩
    rw [rtake_eq_cseg hz (hocc t ht.le) (by omega), take_eq_cseg hz (hocc (t + 1) ht) (by omega)]
    congr 1
    omega
  let arc : ∀ t, t < p → {a : ι × ι × ℕ // k ≤ a.2.2 ∧
      SuffixPrefixMatch.IsSPM (Set.range R) (R a.1) (R a.2.1) a.2.2} :=
    fun t ht => ⟨(j t, j (t + 1), b t + (R (j t)).length - b (t + 1)), harc t ht⟩
  refine ⟨List.ofFn fun t : Fin p => arc t t.2, ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa [List.ofFn_eq_nil_iff] using hp.ne'
  · rw [Omnitig.IsWalk, List.isChain_iff_getElem]
    intro i hi
    simp [arc, overlapGraph]
  · intro a ha c hc
    simp only [List.getLast?_eq_getElem?, List.head?_eq_getElem?, List.getElem?_ofFn,
      List.length_ofFn] at ha hc
    simp only [show p - 1 < p by omega, hp, ↓reduceDIte] at ha hc
    simp only [Option.mem_def, Option.some.injEq] at ha hc
    rw [← ha, ← hc]
    simp only [overlapGraph, arc, Nat.sub_add_cancel hp, hjp]
  · have hsp : spelling (overlapGraph R k) (List.ofFn fun t : Fin p => arc t t.2) =
        (List.ofFn fun t : Fin p => cseg hz (b t) (b (t + 1) - b t)).flatten := by
      rw [spelling, List.flatMap_def, List.map_ofFn]
      congr 2
      funext t
      simp only [Function.comp, overlapGraph, arc]
      have h₃ := hov t t.2
      rw [take_eq_cseg hz (hocc t t.2.le) (by omega)]
      congr 1
      omega
    obtain ⟨hfl, -⟩ :=
      flatten_eq_cseg hz (List.ofFn fun t : Fin p => cseg hz (b t) (b (t + 1) - b t)) b
        (fun i hi => (hs i (by simpa using hi)).le) (fun i hi => by simp)
    rw [hsp, hfl]
    simp only [List.length_ofFn, hbp, Nat.add_sub_cancel_left]
    exact cseg_isRotated hz _

/-- Under sufficient coverage, such a chain exists. -/
private theorem exists_chain (R : ι → List α) {l₁ l₂ : ℕ} (hl : l₂ < l₁) {z : List α}
    (hz : 0 < z.length) (hcov : SufficientlyCovered R l₁ l₂ z) :
    ∃ p, 0 < p ∧ ∃ (b : ℕ → ℕ) (j : ℕ → ι), b p = b 0 + z.length ∧ j p = j 0 ∧
      (∀ t ≤ p, OccursAt z (R (j t)) (b t)) ∧ (∀ t < p, b t < b (t + 1)) ∧
      (∀ t < p, b t + (R (j t)).length < b (t + 1) + (R (j (t + 1))).length) ∧
      (∀ t < p, b (t + 1) + l₂ ≤ b t + (R (j t)).length) := by
  obtain ⟨sp, jp, r, hsp₁, hsp₂, hjp, hoccp, hM⟩ : ∃ (sp : ℕ → ℕ) (jp : ℕ → ι) (r : ℕ),
      (∀ i, i ≤ sp i) ∧ (∀ i, sp i < i + (l₁ - l₂)) ∧ (∀ i, l₁ ≤ (R (jp i)).length) ∧
      (∀ i, OccursAt z (R (jp i)) (sp i)) ∧ (∀ i, (R (jp i)).length ≤ (R (jp r)).length) := by
    choose S hS₁ hS₂ J hJ hocc using cover_all hz hcov
    obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image (Finset.range z.length)
      (fun r => (R (J r)).length) ⟨0, Finset.mem_range.2 hz⟩
    rw [Finset.mem_range] at hr
    refine ⟨fun i => S (i % z.length) + z.length * (i / z.length), fun i => J (i % z.length), r,
      fun i => ?_, fun i => ?_, fun i => hJ _, fun i => occursAt_add_mul (hocc _) _, fun i => ?_⟩
    · change i ≤ S (i % z.length) + z.length * (i / z.length)
      have := hS₁ (i % z.length)
      have := Nat.mod_add_div i z.length
      omega
    · change S (i % z.length) + z.length * (i / z.length) < i + (l₁ - l₂)
      have := hS₂ (i % z.length)
      have := Nat.mod_add_div i z.length
      omega
    · simp only [Nat.mod_eq_of_lt hr]
      exact hmax _ (Finset.mem_range.2 (Nat.mod_lt _ hz))
  obtain ⟨win, hwin₀, hwin⟩ : ∃ win : ℕ → ℕ, win 0 = r ∧
      ∀ t, win (t + 1) = sp (win t) + (R (jp (win t))).length + 1 - l₁ :=
    ⟨fun t => Nat.rec (motive := fun _ => ℕ) r
      (fun _ w => sp w + (R (jp w)).length + 1 - l₁) t, rfl, fun _ => rfl⟩
  have hA : ∀ t, sp (win t) < sp (win (t + 1)) := by
    intro t
    have := hsp₁ (win (t + 1))
    have := hjp (win t)
    have := hwin t
    omega
  have hB : ∀ t, sp (win (t + 1)) + l₂ ≤ sp (win t) + (R (jp (win t))).length := by
    intro t
    have := hsp₂ (win (t + 1))
    have := hjp (win t)
    have := hwin t
    omega
  have hC : ∀ t, sp (win t) + (R (jp (win t))).length <
      sp (win (t + 1)) + (R (jp (win (t + 1)))).length := by
    intro t
    have := hsp₁ (win (t + 1))
    have := hjp (win (t + 1))
    have := hjp (win t)
    have := hwin t
    omega
  have hgrow : ∀ t, sp (win 0) + t ≤ sp (win t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => have := hA t; omega
  have hex : ∃ t, sp (win 0) + z.length ≤ sp (win t) := ⟨z.length, hgrow _⟩
  classical
  have hspec := Nat.find_spec hex
  have hmin : ∀ t < Nat.find hex, ¬ sp (win 0) + z.length ≤ sp (win t) :=
    fun t ht => Nat.find_min hex ht
  have hp : 0 < Nat.find hex := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0] at hspec
    omega
  refine ⟨Nat.find hex, hp, fun t => if t < Nat.find hex then sp (win t) else sp (win 0) + z.length,
    fun t => if t < Nat.find hex then jp (win t) else jp (win 0), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [lt_irrefl, hp, ↓reduceIte]
  · simp only [lt_irrefl, hp, ↓reduceIte]
  · intro t ht
    rcases ht.lt_or_eq with h | rfl
    · simp only [h, ↓reduceIte]
      exact hoccp _
    · simp only [lt_irrefl, ↓reduceIte]
      simpa using occursAt_add_mul (hoccp (win 0)) 1
  · intro t ht
    by_cases h : t + 1 < Nat.find hex
    · simp only [ht, h, ↓reduceIte]
      exact hA t
    · have := hmin t ht
      simp only [ht, h, ↓reduceIte]
      omega
  · intro t ht
    by_cases h : t + 1 < Nat.find hex
    · simp only [ht, h, ↓reduceIte]
      exact hC t
    · have := hmin t ht
      have hMt := hM (win t)
      rw [← hwin₀] at hMt
      simp only [ht, h, ↓reduceIte]
      omega
  · intro t ht
    by_cases h : t + 1 < Nat.find hex
    · simp only [ht, h, ↓reduceIte]
      exact hB t
    · have h' : t + 1 = Nat.find hex := by omega
      have := hB t
      rw [← h'] at hspec
      simp only [ht, h, ↓reduceIte]
      omega

/-- **Theorem 2: for `1 ≤ l₂ < l₁` and `k ≤ l₂`, overlap graphs are coverage-preserving.** For
coverage parameters `1 ≤ l₂ < l₁` and every `k ≤ l₂`, the overlap multigraph `O_k(R)` spells every
string of `C(R, l₁, l₂, φ)`.

Source: C. Jain, "Coverage-preserving sparsification of overlap graphs for long-read assembly",
Bioinformatics 39(3) (2023), btad124, Section 3, Theorem 2 and Lemmas 1–4. -/
theorem isCoveragePreserving_overlapGraph (R : ι → List α) {l₁ l₂ k : ℕ} (φ : ℕ)
    (hl : l₂ < l₁) (hl₂ : 0 < l₂) (hk : k ≤ l₂) :
    IsCoveragePreserving (overlapGraph R k) R l₁ l₂ φ := by
  rintro z ⟨hz, -, hcov⟩
  have hz' : 0 < z.length := List.length_pos_iff.2 hz
  obtain ⟨p, hp, b, j, hbp, hjp, hocc, hs, he, hov⟩ := exists_chain R hl hz' hcov
  exact spells_overlapGraph_of_chain R hl₂ hk hz' hp b j hbp hjp hocc hs he hov

end Domains.Biology.ComputationalBiology.CoveragePreservingAssemblyGraphs
