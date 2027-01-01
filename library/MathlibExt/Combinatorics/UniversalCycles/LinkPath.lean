/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic

/-!
# Exact path absorbers from separated root windows

Place the prescribed windows at the end of consecutive blocks of starting positions. Without
the prescribed windows, each remaining interval has length divisible by the path length.
With them, the whole interval does. Long buffers make every piece a simple tight path, even
when prescribed sets share vertices.
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Ordering an edge with prescribed first letter.** If $r>0$, an $r$-set $e$ can
be ordered as an injective word starting at any prescribed $x\in e$, with image $e$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: ordered windows;
elementary ordering used here)][glockJoosKuhnOsthus2020]. -/
public theorem order_edge_with_first_letter {V : Type*} [DecidableEq V] {r : ℕ} (hr : 0 < r)
    (e : Finset V) (hc : e.card = r) (x : V) (hx : x ∈ e) :
    ∃ a : Fin r ↪ V, Finset.univ.image a = e ∧ a ⟨0, hr⟩ = x := by
  classical
  let base : Fin r ≃ ↥e := Fintype.equivOfCardEq (by simp [hc])
  let mark := base.symm ⟨x, hx⟩
  let perm := (Equiv.swap (⟨0, hr⟩ : Fin r) mark).trans base
  let a := perm.toEmbedding.trans (Function.Embedding.subtype (· ∈ e))
  refine ⟨a, ?_, ?_⟩
  · ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, eq⟩ ↦ eq ▸ (perm i).property, fun h ↦ ⟨perm.symm ⟨v, h⟩,
      congrArg Subtype.val (perm.apply_symm_apply _)⟩⟩
  · change (base ((Equiv.swap _ mark) ⟨0, hr⟩)).val = x
    rw [Equiv.swap_apply_left]; exact congrArg Subtype.val (base.apply_symm_apply _)

/-- **Ordering an edge with two prescribed ends.** Given $k\ge2$ and distinct $a,b$ in a
$k$-set $e$, there is an injective word listing $e$ with $a$ first and $b$ last.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: ordered windows; endpoint
ordering)][glockJoosKuhnOsthus2020]. -/
public theorem order_edge_with_endpoints {V : Type*} [DecidableEq V] {k : ℕ} (hk : 2 ≤ k)
    (e : Finset V) (size : e.card = k) (a b : V) (ha : a ∈ e) (hb : b ∈ e) (ab : a ≠ b) :
    ∃ w : Fin k ↪ V, Finset.univ.image w = e ∧ w ⟨0, by omega⟩ = a ∧ w ⟨k - 1, by omega⟩ = b := by
  classical
  let first : Fin k := ⟨0, by omega⟩
  let last : Fin k := ⟨k - 1, by omega⟩
  obtain ⟨f, onto, atA⟩ := order_edge_with_first_letter (by omega : 0 < k) e size a ha
  obtain ⟨j, _, bj⟩ := Finset.mem_image.mp (onto.symm ▸ hb)
  let swap := Equiv.swap last j
  have fixed : swap first = first := Equiv.swap_apply_of_ne_of_ne
    (fun h ↦ by have eq := congrArg Fin.val h; dsimp [first, last] at eq; omega)
    (fun h ↦ ab (atA.symm.trans ((congrArg f h).trans bj)))
  refine ⟨swap.toEmbedding.trans f, ?_, ?_, ?_⟩
  · rw [← onto]; ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, eq⟩ ↦ ⟨swap i, eq⟩, fun ⟨i, eq⟩ ↦ ⟨swap.symm i, by
      change f (swap (swap.symm i)) = v; rwa [swap.apply_symm_apply]⟩⟩
  · change f (swap first) = a; rw [fixed]; exact atA
  · change f (Equiv.swap last j last) = b; rw [Equiv.swap_apply_left, bj]

/-- **Edge family of a tight path.** Take a simple word of length $r+q-1$ with truncated natural
subtraction. At each of the first $q$ positions form the set of the next $r$ letters, retaining
distinct windows as sets. For $r,q>0$ these are the edges of the tight path. For $q=0$ there are
no starts and the family is empty. For $r=0$ and $q>0$, all windows are empty and their image is
the one-element family $\{\varnothing\}$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight walks; linear
interval convention)][glockJoosKuhnOsthus2020]. -/
@[expose] public def pathCopy {V : Type*} [DecidableEq V] (r q : ℕ) (f : Fin (r + q - 1) ↪ V) :
    Finset (Finset V) := Finset.univ.image fun i : Fin q ↦ Finset.univ.image fun j : Fin r ↦
      f ⟨i.val + j.val, by have h := i.isLt; have h' := j.isLt; omega⟩

/-- **Path windows commute with injective relabeling.** Applying an injection to a word
sends each of its $q$ successive windows of length $r$ to its image. The resulting edge
family is the image of the original path family.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight paths; injective
transport)][glockJoosKuhnOsthus2020]. -/
public theorem path_copy_image {V W : Type*} [DecidableEq V] [DecidableEq W] {r q : ℕ}
    (f : Fin (r + q - 1) ↪ V) (g : V ↪ W) :
    pathCopy r q (f.trans g) = (pathCopy r q f).image (Finset.image g) := by
  simp only [pathCopy, Finset.image_image, Function.comp_def]; rfl

/-- **Number of edges of a simple tight path.** For $r>0$ an injective word on
$r+q-1$ positions has exactly $q$ distinct consecutive $r$-windows, with subtraction
truncated at zero.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight paths as
links)][glockJoosKuhnOsthus2020]. -/
public theorem card_path_copy {V : Type*} [DecidableEq V] {r q : ℕ} (hr : 0 < r)
    (f : Fin (r + q - 1) ↪ V) : (pathCopy r q f).card = q := by
  classical
  let win (i : Fin q) := Finset.univ.image fun j : Fin r ↦
    f ⟨i.val + j.val, by have h := i.isLt; have h' := j.isLt; omega⟩
  have order (i j : Fin q) (he : win i = win j) : j.val ≤ i.val := by
    let a : Fin (r + q - 1) := ⟨i.val, by have h := i.isLt; omega⟩
    have hm : f a ∈ win i := Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, rfl⟩
    obtain ⟨l, _, hh⟩ := Finset.mem_image.mp (he ▸ hm)
    have hval : j.val + l.val = i.val := congrArg Fin.val (f.injective hh)
    omega
  have hinj : Function.Injective win := fun i j he ↦ Fin.ext (Nat.le_antisymm
    (order j i he.symm) (order i j he))
  change (Finset.univ.image win).card = q
  rw [Finset.card_image_of_injective _ hinj]; simp

/-- **Every letter of a link path occurs in a face.** For $r>0$, every position of a
simple $r$-uniform path of $r+1$ edges belongs to at least one of its faces.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight paths as
links)][glockJoosKuhnOsthus2020]. -/
public theorem link_path_vertex_in_face {V : Type*} [DecidableEq V] {r : ℕ} (hr : 0 < r)
    (w : Fin (r + (r + 1) - 1) ↪ V) (j : Fin (r + (r + 1) - 1)) :
    ∃ e ∈ pathCopy r (r + 1) w, w j ∈ e := by
  let t : Fin (r + 1) := ⟨min r j.val, by omega⟩
  let s : Fin r := ⟨j.val - t.val, by dsimp [t]; have hj := j.isLt; omega⟩
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ t), Finset.mem_image.mpr
    ⟨s, Finset.mem_univ _, congrArg w (Fin.ext ?_)⟩⟩
  change t.val + s.val = j.val
  dsimp [t, s]; omega

/-- **Exact tight-path partition.** A family of sets has a partition into tight $r$-uniform
paths of $q$ edges if it is the union of the pairwise edge-disjoint edge families of a finite
set of injective path copies.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: decomposition into a fixed template; tight paths)][glockKuhnLoOsthus2023]. -/
@[expose] public def HasPathPartition {V : Type*} [DecidableEq V] (r q : ℕ)
    (H : Finset (Finset V)) : Prop :=
  ∃ C : Finset (Fin (r + q - 1) ↪ V),
    (↑C : Set (Fin (r + q - 1) ↪ V)).PairwiseDisjoint (pathCopy r q) ∧ C.biUnion (pathCopy r q) = H

/-- **Partition by blocks of consecutive windows.** A family of disjoint blocks of $q$
consecutive length-$r$ windows in a word is partitioned by tight paths if each corresponding
word segment of length $r+q-1$ is injective and no edge occurs in blocks of different
indices. The start map may be any function on the finite set of block indices.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight walks; interval
partition criterion)][glockJoosKuhnOsthus2020]. -/
public theorem path_partition_intervals {V : Type*} [DecidableEq V] {r q : ℕ} (I : Finset ℕ)
    (start : ℕ → ℕ) (w : ℕ → V) (good : ∀ i ∈ I,
      Function.Injective fun j : Fin (r + q - 1) ↦ w (start i + j.val))
    (E : ℕ → Finset V) (win : ∀ s, E s = Finset.univ.image fun j : Fin r ↦ w (s + j.val))
    (uniq : ∀ i ∈ I, ∀ j ∈ I, ∀ x < q, ∀ y < q,
      E (start i + x) = E (start j + y) → i = j) :
    HasPathPartition r q (I.biUnion fun i ↦ (Finset.range q).image fun x ↦ E (start i + x)) := by
  classical
  let f (i : ↥I) : Fin (r + q - 1) ↪ V := ⟨_, good i i.property⟩
  have he (i : ↥I) : pathCopy r q (f i) = (Finset.range q).image (fun x ↦ E (start i + x)) := by
    ext s
    simp only [pathCopy, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range, win]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x.val, x.isLt, by simpa only [Nat.add_assoc, f, Function.Embedding.coeFn_mk] using hx⟩
    · rintro ⟨x, hx, heq⟩
      exact ⟨⟨x, hx⟩, by simpa only [Nat.add_assoc, f, Function.Embedding.coeFn_mk] using heq⟩
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · intro a ha b hb hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    apply Finset.disjoint_left.mpr
    intro s hs ht
    rw [he] at hs ht
    obtain ⟨x, hx, h⟩ := Finset.mem_image.mp hs
    obtain ⟨y, hy, h'⟩ := Finset.mem_image.mp ht
    exact hne (congrArg f (Subtype.ext (uniq _ i.property _ j.property x (Finset.mem_range.mp hx)
      y (Finset.mem_range.mp hy) (h.trans h'.symm))))
  · ext s
    simp only [Finset.image_biUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, he]
    exact ⟨fun ⟨i, h⟩ ↦ ⟨i, i.property, h⟩, fun ⟨i, hi, h⟩ ↦ ⟨⟨i, hi⟩, h⟩⟩

end MathlibExt.Combinatorics.UniversalCycles
