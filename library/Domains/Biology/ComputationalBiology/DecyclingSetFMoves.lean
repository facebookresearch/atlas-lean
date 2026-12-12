/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.MykkeltveitDecyclingSet
public import MathlibExt.Combinatorics.Words.UniversalHittingSet

/-!
# F-moves between minimum decycling sets of the de Bruijn graph

Words of length $k + 1$ over the alphabet $\{0, \dots, \sigma - 1\}$, `x : Fin (k + 1) → Fin σ`,
are the nodes of the complete de Bruijn graph of order $k + 1$ (`DeBruijnAdj`), and a set of
words is decycling (`IsDecyclingSet`) when it meets every closed walk. For a word
`f : Fin k → Fin σ` of length $k$, the left companions of `f` are the words $af$ = `Fin.cons a f`
and its right companions are the words $fa$ = `Fin.snoc f a`. Every left companion of `f` has an
arc to every right companion of `f`, and these are all the arcs leaving a left companion and all
the arcs entering a right companion. The F-move at `f` replaces the left companions of a set `M`
by the right companions, $fM = (M \setminus \mathrm{lc}(f)) \cup \mathrm{rc}(f)$, and the RF-move
replaces the right companions by the left ones. An F-move is valid when $\mathrm{lc}(f) \subseteq
M$, an RF-move when $\mathrm{rc}(f) \subseteq M$, and an I-move at `f` performs the replacement
$fM$ when every letter `a` has $af \in M$ or $fa \in M$ and neither all left nor all right
companions of `f` lie in `M`.

The remaining path length of a set `M` of words (`remainingPathLength`) is measured in vertices:
for a decycling set it is the largest number of vertices of a walk of the de Bruijn graph that
avoids `M`, so every window of one more consecutive words meets `M` (the window guarantee of a
sketching method that selects the words of `M`).

## Main definitions

* `leftCompanions`, `rightCompanions`: the companion sets $\mathrm{lc}(f)$ and $\mathrm{rc}(f)$.
* `fMove`, `rfMove`, `IsValidIMove`: F-moves, RF-moves and valid I-moves.
* `remainingPathLength`: the remaining path length, through the walk predicate `HitsWalks`.

## Main results

* `isDecyclingSet_iff_exists_hitsWalks` and
  `IsDecyclingSet.hitsWalks_iff_remainingPathLength_lt`: a set has a window guarantee exactly when
  it is decycling, and then the windows of $w$ words that always meet it are those with
  $w > \ell(M)$, the remaining path length.
* `IsMinimumDecyclingSet.existsUnique_mem_tupleRotationOrbit` and
  `IsMinimumDecyclingSet.ncard_eq`: a minimum decycling set has exactly one word in each rotation
  class, so its size is the number of rotation classes (necklaces).
* `IsDecyclingSet.exists_rightCompanions_subset`, `IsDecyclingSet.exists_leftCompanions_subset`
  and `IsMinimumDecyclingSet.exists_leftCompanions_subset_and_rightCompanions_subset`
  (Proposition 1): over a nonempty alphabet every decycling set contains the left companions of
  some word and the right companions of some word.
* `IsDecyclingSet.fMove`, `IsMinimumDecyclingSet.fMove` (Proposition 2),
  `IsMinimumDecyclingSet.rfMove` and `IsMinimumDecyclingSet.fMove_of_isValidIMove`: every F-move
  keeps a set decycling, and valid F-moves, valid RF-moves and valid I-moves preserve minimum
  decycling sets; `rfMove_fMove` and `fMove_rfMove`: in a minimum decycling set the RF-move
  undoes a valid F-move and the F-move undoes a valid RF-move.
* `fMove_comm` (Lemma 1): two valid F-moves at different words of a minimum decycling set stay
  valid after each other and commute.
* `remainingPathLength_fMove_le`, `remainingPathLength_le_fMove`,
  `remainingPathLength_rfMove_le`, `remainingPathLength_le_rfMove` (Proposition 7): on a decycling
  set any F-move or RF-move raises the remaining path length by at most one, and a valid one
  lowers it by at most one. The first of these also bounds the increase by an I-move, and
  `remainingPathLength_le_fMove_of_ncard_le` gives $\ell(M) \le (r + 1)\ell(fM) + r$ when the
  move adds at most $r$ right companions, so `remainingPathLength_le_two_mul_fMove_add_one` gives
  $\ell(M) \le 2\ell(fM) + 1$ for a valid I-move over the binary alphabet.

Conjectures 1 and 2 of the source, on reaching every minimum decycling set from Mykkeltveit's set by
F-moves and I-moves and on the I-moves available in each component, are not stated here.

## Derived corrections

The source states Lemma 1 for any two valid F-moves $f_1, f_2$. For $f_1 = f_2$ the move need not
stay valid: over the binary alphabet with words of length two, the F-move at `![0]` is valid in the
minimum decycling set $\{00, 10, 11\}$ but not in the result $\{00, 01, 11\}$, so `fMove_comm`
assumes $f_1 \ne f_2$. Proposition 1 needs a nonempty alphabet: for $\sigma = 0$ and $k \ge 1$
there is no word `f` at all. The source's bound "decrease by half" for I-moves is proved here when
the move adds at most one right companion, which holds for every valid I-move over the binary
alphabet; for larger alphabets the bound proved is the weaker $\ell(M) \le (r + 1)\ell(fM) + r$.

## References

* G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee using
  minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1 (Propositions 1 and 2),
  Sections 4.2 and 4.3 (I-moves, Conjectures 1 and 2), Section 5.2 (Proposition 7) and
  Supplementary Material Section 2 (Lemma 1), https://doi.org/10.48550/arXiv.2311.03592.
* J. Mykkeltveit, *A proof of Golomb's conjecture for the de Bruijn graph*, Journal of
  Combinatorial Theory, Series B 13 (1972), 40–45, doi:10.1016/0095-8956(72)90006-8.
-/

namespace Domains.Biology.ComputationalBiology.DecyclingSetFMoves

open MetaMathlibExt MetaMathlibExt.UniversalHittingSet
open Domains.Biology.ComputationalBiology.MykkeltveitDecyclingSet

variable {σ k : ℕ}

@[expose] public section

/-- **Left companions.** For a word `f : Fin k → Fin σ` of length $k$, the left companions of `f`
are the words $af$ = `Fin.cons a f` of length $k + 1$, for the letters `a : Fin σ`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1 ($\mathrm{lc}(f)$). -/
def leftCompanions (f : Fin k → Fin σ) : Set (Fin (k + 1) → Fin σ) :=
  Set.range fun a => (Fin.cons a f : Fin (k + 1) → Fin σ)

/-- **Right companions.** For a word `f : Fin k → Fin σ` of length $k$, the right companions of
`f` are the words $fa$ = `Fin.snoc f a` of length $k + 1$, for the letters `a : Fin σ`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1 ($\mathrm{rc}(f)$). -/
def rightCompanions (f : Fin k → Fin σ) : Set (Fin (k + 1) → Fin σ) :=
  Set.range fun a => (Fin.snoc f a : Fin (k + 1) → Fin σ)

/-- **F-move.** For a word `f : Fin k → Fin σ` and a set `M` of words of length $k + 1$, the
F-move at `f` gives $fM = (M \setminus \mathrm{lc}(f)) \cup \mathrm{rc}(f)$, with
$\mathrm{lc}(f)$ = `leftCompanions f` and $\mathrm{rc}(f)$ = `rightCompanions f`. The move is valid
when `leftCompanions f ⊆ M`. The left companions are removed before the right companions are added;
the order matters only for a homopolymer $a^{k+1}$, which `cons_eq_snoc_iff` shows to be both.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1 (F-moves; the source writes
$fM \triangleq M \cup \mathrm{rc}(f) \setminus \mathrm{lc}(f)$ and describes the move as exchanging
the left companions for the right ones). -/
def fMove (f : Fin k → Fin σ) (M : Set (Fin (k + 1) → Fin σ)) : Set (Fin (k + 1) → Fin σ) :=
  (M \ leftCompanions f) ∪ rightCompanions f

/-- **RF-move.** For a word `f : Fin k → Fin σ` and a set `M` of words of length $k + 1$, the
RF-move at `f` gives $(M \setminus \mathrm{rc}(f)) \cup \mathrm{lc}(f)$, with
$\mathrm{rc}(f)$ = `rightCompanions f` and $\mathrm{lc}(f)$ = `leftCompanions f`. The move is valid
when `rightCompanions f ⊆ M`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1 (RF-moves). -/
def rfMove (f : Fin k → Fin σ) (M : Set (Fin (k + 1) → Fin σ)) : Set (Fin (k + 1) → Fin σ) :=
  (M \ rightCompanions f) ∪ leftCompanions f

/-- **Valid I-move.** For a word `f : Fin k → Fin σ` and a set `M` of words of length $k + 1$, the
I-move at `f` is valid when every letter `a` has $af$ = `Fin.cons a f` in `M` or $fa$ =
`Fin.snoc f a` in `M`, while neither `leftCompanions f ⊆ M` (an F-move) nor
`rightCompanions f ⊆ M` (an RF-move) holds. The move then replaces `M` by `fMove f M`: the left
companions in `M` are exchanged for the matching right companions.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.2 (I-moves $f|m$, which
exclude the F-move and the RF-move), and Supplementary Material Section 2, Figure 4 c) (the pebble
picture). -/
def IsValidIMove (f : Fin k → Fin σ) (M : Set (Fin (k + 1) → Fin σ)) : Prop :=
  (∀ a, (Fin.cons a f : Fin (k + 1) → Fin σ) ∈ M ∨ (Fin.snoc f a : Fin (k + 1) → Fin σ) ∈ M) ∧
    ¬ leftCompanions f ⊆ M ∧ ¬ rightCompanions f ⊆ M

/-- **Remaining path length.** For a set `M` of words `Fin k → Fin σ`, the remaining path length is
the supremum in `ℕ` of the numbers `l` such that some walk of `l` vertices of the de Bruijn graph
avoids `M`, that is `¬ HitsWalks M l`. When these numbers are unbounded, as for a set that is not
decycling, `sSup` on `ℕ` gives `0`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 5.2 (the length of the longest
path of the DAG left after removing `M`, counted in vertices as in the proof of Proposition 7). -/
noncomputable def remainingPathLength (M : Set (Fin k → Fin σ)) : ℕ :=
  sSup {l | ¬ HitsWalks M l}

end

/-! ### Arcs and companions -/

/-- **The two arc predicates agree.** For words `x y : Fin k → Fin σ`, `DeBruijnAdj x y` holds if
and only if `IsDeBruijnArc x y` holds.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 2 (the de Bruijn graph
$D_k$). -/
public theorem deBruijnAdj_iff_isDeBruijnArc {x y : Fin k → Fin σ} :
    DeBruijnAdj x y ↔ IsDeBruijnArc x y :=
  Iff.rfl

/-- **Arcs as suffix–prefix overlaps.** For words `x y : Fin (k + 1) → Fin σ`, there is an arc
`DeBruijnAdj x y` if and only if the suffix `Fin.tail x` of length $k$ of `x` equals the prefix
`Fin.init y` of length $k$ of `y`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 2 (the de Bruijn graph
$D_k$). -/
public theorem deBruijnAdj_iff_tail_eq_init {x y : Fin (k + 1) → Fin σ} :
    DeBruijnAdj x y ↔ Fin.tail x = Fin.init y := by
  constructor
  · intro h
    funext j
    have := h j.castSucc (by simp)
    simp only [Fin.tail, Fin.init]
    rw [this]
    rfl
  · intro h i hi
    have := congrFun h ⟨i, by omega⟩
    simp only [Fin.tail, Fin.init] at this
    convert this.symm using 2 <;> exact Fin.ext rfl

/-- **Membership in the left companions.** For words `f : Fin k → Fin σ` and
`x : Fin (k + 1) → Fin σ`, `x ∈ leftCompanions f` if and only if the suffix `Fin.tail x` equals
`f`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1 (left companions share the
suffix `f`). -/
public theorem mem_leftCompanions_iff {f : Fin k → Fin σ} {x : Fin (k + 1) → Fin σ} :
    x ∈ leftCompanions f ↔ Fin.tail x = f := by
  constructor
  · rintro ⟨a, rfl⟩
    exact Fin.tail_cons _ _
  · intro h
    exact ⟨x 0, by rw [← h]; exact Fin.cons_self_tail x⟩

/-- **Membership in the right companions.** For words `f : Fin k → Fin σ` and
`x : Fin (k + 1) → Fin σ`, `x ∈ rightCompanions f` if and only if the prefix `Fin.init x` equals
`f`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1 (right companions share the
prefix `f`). -/
public theorem mem_rightCompanions_iff {f : Fin k → Fin σ} {x : Fin (k + 1) → Fin σ} :
    x ∈ rightCompanions f ↔ Fin.init x = f := by
  constructor
  · rintro ⟨a, rfl⟩
    exact Fin.init_snoc _ _
  · intro h
    exact ⟨x (Fin.last k), by rw [← h]; exact Fin.snoc_init_self x⟩

/-- **Out-neighbours are right companions.** For words `x y : Fin (k + 1) → Fin σ`, there is an
arc `DeBruijnAdj x y` if and only if `y` is a right companion of the suffix `Fin.tail x`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1, proof of Proposition 1
(every outgoing edge of a left companion of $f_m$ enters a right companion of $f_m$). -/
public theorem deBruijnAdj_iff_mem_rightCompanions {x y : Fin (k + 1) → Fin σ} :
    DeBruijnAdj x y ↔ y ∈ rightCompanions (Fin.tail x) := by
  rw [mem_rightCompanions_iff, deBruijnAdj_iff_tail_eq_init, eq_comm]

/-- **In-neighbours are left companions.** For words `x y : Fin (k + 1) → Fin σ`, there is an arc
`DeBruijnAdj x y` if and only if `x` is a left companion of the prefix `Fin.init y`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1, proof of Proposition 1
(edges traversed in the reverse direction). -/
public theorem deBruijnAdj_iff_mem_leftCompanions {x y : Fin (k + 1) → Fin σ} :
    DeBruijnAdj x y ↔ x ∈ leftCompanions (Fin.init y) := by
  rw [mem_leftCompanions_iff, deBruijnAdj_iff_tail_eq_init]

/-- **Companions form a complete bipartite block.** For a word `f : Fin k → Fin σ` and letters
`a b : Fin σ`, there is an arc from the left companion `Fin.cons a f` to the right companion
`Fin.snoc f b`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1, Figure 1 a) (the companions
induce a directed complete bipartite $K_{\sigma,\sigma}$). -/
public theorem deBruijnAdj_cons_snoc (f : Fin k → Fin σ) (a b : Fin σ) :
    DeBruijnAdj (Fin.cons a f : Fin (k + 1) → Fin σ) (Fin.snoc f b : Fin (k + 1) → Fin σ) := by
  rw [deBruijnAdj_iff_tail_eq_init, Fin.tail_cons, Fin.init_snoc]

/-- **Only homopolymers are both companions.** For a word `f : Fin k → Fin σ` and letters
`a b : Fin σ`, the left companion `Fin.cons a f` equals the right companion `Fin.snoc f b` if and
only if every letter of `f` is `a` and `b = a`, that is, both are the homopolymer $a^{k+1}$.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1 (the homopolymers are the
only $k$-mers that are both a left and a right companion of the same word). -/
public theorem cons_eq_snoc_iff {f : Fin k → Fin σ} {a b : Fin σ} :
    (Fin.cons a f : Fin (k + 1) → Fin σ) = Fin.snoc f b ↔ (∀ i, f i = a) ∧ b = a := by
  constructor
  · intro h
    have hf : ∀ n (hn : n < k), f ⟨n, hn⟩ = a := by
      intro n
      induction n with
      | zero =>
        intro hn
        have := congrFun h (Fin.castSucc ⟨0, hn⟩)
        rw [Fin.snoc_castSucc] at this
        rw [← this]
        rfl
      | succ n ih =>
        intro hn
        have := congrFun h (Fin.castSucc ⟨n + 1, hn⟩)
        rw [Fin.snoc_castSucc] at this
        rw [← this, ← ih (by omega)]
        exact Fin.cons_succ (α := fun _ => Fin σ) a f ⟨n, by omega⟩
    refine ⟨fun i => hf i.1 i.2, ?_⟩
    have := congrFun h (Fin.last k)
    rw [Fin.snoc_last] at this
    rw [← this]
    rcases k with _ | k
    · rfl
    · exact (Fin.cons_succ (α := fun _ => Fin σ) a f (Fin.last k)).trans (hf k (by omega))
  · rintro ⟨hf, rfl⟩
    have hc : ∀ i, (Fin.cons b f : Fin (k + 1) → Fin σ) i = b := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rw [Fin.cons_succ, hf]
    have hs : ∀ i, (Fin.snoc f b : Fin (k + 1) → Fin σ) i = b := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
      · rw [Fin.snoc_castSucc, hf]
    funext i
    rw [hc, hs]

/-! ### Rotation classes -/

private theorem mem_orbit_trans {n : ℕ} {x y z : Fin n → Fin σ} (hy : y ∈ tupleRotationOrbit x)
    (hz : z ∈ tupleRotationOrbit y) : z ∈ tupleRotationOrbit x := by
  obtain ⟨m, rfl⟩ := hy
  obtain ⟨m', rfl⟩ := hz
  exact ⟨m + m', by rw [pow_add, Equiv.Perm.coe_mul]; rfl⟩

private theorem mem_orbit_symm {n : ℕ} {x y : Fin n → Fin σ} (hy : y ∈ tupleRotationOrbit x) :
    x ∈ tupleRotationOrbit y := by
  obtain ⟨m, rfl⟩ := hy
  have ho := orderOf_pos (finRotate n)
  refine ⟨m * (orderOf (finRotate n) - 1), ?_⟩
  have h1 : (finRotate n) ^ (m + m * (orderOf (finRotate n) - 1)) = 1 := by
    rw [show m + m * (orderOf (finRotate n) - 1) = m * orderOf (finRotate n) by
      rcases Nat.exists_eq_add_of_lt ho with ⟨t, ht⟩
      rw [ht]
      simp only [zero_add, Nat.add_sub_cancel]
      ring, pow_mul', pow_orderOf_eq_one, one_pow]
  have h2 : x = x ∘ ⇑((finRotate n) ^ (m + m * (orderOf (finRotate n) - 1))) := by
    rw [h1]
    rfl
  conv_lhs => rw [h2]
  rw [pow_add, Equiv.Perm.coe_mul]
  rfl

private theorem orbit_eq_of_mem {n : ℕ} {x y : Fin n → Fin σ} (hy : y ∈ tupleRotationOrbit x) :
    tupleRotationOrbit y = tupleRotationOrbit x := by
  ext z
  exact ⟨fun hz => mem_orbit_trans hy hz, fun hz => mem_orbit_trans (mem_orbit_symm hy) hz⟩

/-- **A left and a right companion of the same letter are rotations.** For a word
`f : Fin k → Fin σ` and a letter `a`, the right companion `Fin.snoc f a` lies in the rotation
class `tupleRotationOrbit` of the left companion `Fin.cons a f`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Supplementary Material Section 2, proof
of Proposition 3 (the edges $af \to fa$ are each in their own pure cycling register). -/
public theorem snoc_mem_tupleRotationOrbit_cons (f : Fin k → Fin σ) (a : Fin σ) :
    (Fin.snoc f a : Fin (k + 1) → Fin σ) ∈ tupleRotationOrbit (Fin.cons a f) := by
  rw [Fin.snoc_eq_cons_rotate]
  exact comp_finRotate_mem_tupleRotationOrbit _

/-! ### Minimum decycling sets have one word per rotation class -/

/-- **At most one word per rotation class.** For $k \ne 0$, a minimum decycling set `M` of words
`Fin k → Fin σ` (`IsMinimumDecyclingSet M`) and words `x ∈ M`, `y ∈ M` with
`y ∈ tupleRotationOrbit x`, we have `y = x`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4 (every MDS is a PCR set, by
the theorems of Mykkeltveit and Champarnaud); J. Mykkeltveit, *A proof of Golomb's conjecture for
the de Bruijn graph*, Journal of Combinatorial Theory, Series B 13 (1972), 40–45. -/
public theorem IsMinimumDecyclingSet.eq_of_mem_tupleRotationOrbit [NeZero k]
    {M : Set (Fin k → Fin σ)} (hM : IsMinimumDecyclingSet M) {x y : Fin k → Fin σ} (hx : x ∈ M)
    (hy : y ∈ M) (hxy : y ∈ tupleRotationOrbit x) : y = x := by
  by_contra hne
  choose g hg using fun z => hM.1.exists_mem_orbit z
  let h : (Fin k → Fin σ) → Fin k → Fin σ := fun z => if g z = y then x else g z
  have horb : ∀ z, h z ∈ tupleRotationOrbit z := by
    intro z
    dsimp only [h]
    split_ifs with hz
    · have h1 : y ∈ tupleRotationOrbit z := hz ▸ (hg z).1
      exact mem_orbit_trans h1 (mem_orbit_symm hxy)
    · exact (hg z).1
  have hmaps : ∀ z ∈ mykkeltveitSet σ k, h z ∈ M \ {y} := by
    intro z _
    dsimp only [h]
    split_ifs with hz
    · exact ⟨hx, fun h' => hne h'.symm⟩
    · exact ⟨(hg z).2, hz⟩
  have hinj : Set.InjOn h (mykkeltveitSet σ k) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hz : z₂ ∈ tupleRotationOrbit z₁ := by
      rw [← orbit_eq_of_mem (horb z₁), heq, orbit_eq_of_mem (horb z₂)]
      exact self_mem_tupleRotationOrbit z₂
    exact ((existsUnique_mem_orbit_mykkeltveitSet z₁).unique
      ⟨self_mem_tupleRotationOrbit z₁, hz₁⟩ ⟨hz, hz₂⟩)
  have h1 : (mykkeltveitSet σ k).ncard ≤ (M \ {y}).ncard :=
    Set.ncard_le_ncard_of_injOn h hmaps hinj (Set.toFinite _)
  have h2 : (M \ {y}).ncard < M.ncard := Set.ncard_sdiff_singleton_lt_of_mem hy (Set.toFinite _)
  have h3 : M.ncard ≤ (mykkeltveitSet σ k).ncard := hM.2 _ mykkeltveitSet_isDecyclingSet
  omega

/-- **Exactly one word per rotation class.** For $k \ne 0$, a minimum decycling set `M` of words
`Fin k → Fin σ` (`IsMinimumDecyclingSet M`) and a word `x`, exactly one rotation
`y ∈ tupleRotationOrbit x` lies in `M`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4 (every MDS is a PCR set);
J. Mykkeltveit, *A proof of Golomb's conjecture for the de Bruijn graph*, Journal of Combinatorial
Theory, Series B 13 (1972), 40–45. -/
public theorem IsMinimumDecyclingSet.existsUnique_mem_tupleRotationOrbit [NeZero k]
    {M : Set (Fin k → Fin σ)} (hM : IsMinimumDecyclingSet M) (x : Fin k → Fin σ) :
    ∃! y, y ∈ tupleRotationOrbit x ∧ y ∈ M := by
  obtain ⟨y, hy, hyM⟩ := hM.1.exists_mem_orbit x
  refine ⟨y, ⟨hy, hyM⟩, fun z ⟨hz, hzM⟩ => ?_⟩
  exact IsMinimumDecyclingSet.eq_of_mem_tupleRotationOrbit hM hyM hzM
    (mem_orbit_trans (mem_orbit_symm hy) hz)

/-- **The size of a minimum decycling set is the number of necklaces.** For $k \ne 0$ and a minimum
decycling set `M` of words `Fin k → Fin σ` (`IsMinimumDecyclingSet M`), `M.ncard` equals the
number of distinct rotation classes `tupleRotationOrbit x` of such words.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4 (every MDS is a PCR set);
J. Mykkeltveit, *A proof of Golomb's conjecture for the de Bruijn graph*, Journal of Combinatorial
Theory, Series B 13 (1972), 40–45. -/
public theorem IsMinimumDecyclingSet.ncard_eq [NeZero k] {M : Set (Fin k → Fin σ)}
    (hM : IsMinimumDecyclingSet M) :
    M.ncard = (Set.range (tupleRotationOrbit : (Fin k → Fin σ) → Set (Fin k → Fin σ))).ncard := by
  have himg : tupleRotationOrbit '' M = Set.range tupleRotationOrbit := by
    ext O
    constructor
    · rintro ⟨y, -, rfl⟩
      exact ⟨y, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨y, hy, hyM⟩ := hM.1.exists_mem_orbit x
      exact ⟨y, hyM, orbit_eq_of_mem hy⟩
  rw [← himg, Set.InjOn.ncard_image]
  intro x hx y hy hxy
  have : y ∈ tupleRotationOrbit x := by
    rw [hxy]
    exact self_mem_tupleRotationOrbit y
  exact (IsMinimumDecyclingSet.eq_of_mem_tupleRotationOrbit hM hx hy this).symm

/-! ### Closed walks from repeated vertices -/

private theorem IsClosedWalk.apply_add_mul {m : ℕ} {c : ℕ → Fin k → Fin σ} (hc : IsClosedWalk m c)
    (r q : ℕ) : c (r + m * q) = c r := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, hc.2.2, ih]

private theorem IsClosedWalk.apply_mod {m : ℕ} {c : ℕ → Fin k → Fin σ} (hc : IsClosedWalk m c)
    (n : ℕ) : c n = c (n % m) := by
  conv_lhs => rw [← Nat.mod_add_div n m]
  exact IsClosedWalk.apply_add_mul hc _ _

private theorem succ_mod_cases {m : ℕ} (n : ℕ) (hm : 0 < m) :
    (n % m + 1 < m ∧ (n + 1) % m = n % m + 1) ∨ (n % m + 1 = m ∧ (n + 1) % m = 0) := by
  have hr := Nat.mod_lt n hm
  rcases Nat.lt_or_ge (n % m + 1) m with h | h
  · left
    refine ⟨h, ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < m by omega), Nat.mod_eq_of_lt h]
  · right
    refine ⟨by omega, ?_⟩
    rw [Nat.add_mod]
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · rw [Nat.mod_eq_of_lt h1, show n % m + 1 = m by omega, Nat.mod_self]
    · have : m = 1 := by omega
      subst this
      simp [Nat.mod_one]

/- A walk segment `c i → ⋯ → c (i + m)` that returns to `c i` gives a closed walk of length `m`. -/
private theorem isClosedWalk_of_segment {c : ℕ → Fin k → Fin σ} {i m : ℕ} (hm : 0 < m)
    (hadj : ∀ n, i ≤ n → n < i + m → DeBruijnAdj (c n) (c (n + 1))) (hrep : c (i + m) = c i) :
    IsClosedWalk m fun n => c (i + n % m) := by
  refine ⟨hm, fun n => ?_, fun n => by simp⟩
  have hr := Nat.mod_lt n hm
  change DeBruijnAdj (c (i + n % m)) (c (i + (n + 1) % m))
  rcases succ_mod_cases n hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, ← Nat.add_assoc]
    exact hadj (i + n % m) (by omega) (by omega)
  · rw [h2, Nat.add_zero, ← hrep]
    have := hadj (i + n % m) (by omega) (by omega)
    rwa [show i + n % m + 1 = i + m by omega] at this

/- A backward walk segment `c (i + m) → ⋯ → c i` with `c (i + m) = c i` gives a closed walk. -/
private theorem isClosedWalk_of_segment_rev {c : ℕ → Fin k → Fin σ} {i m : ℕ} (hm : 0 < m)
    (hadj : ∀ n, i ≤ n → n < i + m → DeBruijnAdj (c (n + 1)) (c n)) (hrep : c (i + m) = c i) :
    IsClosedWalk m fun n => c (i + m - n % m) := by
  refine ⟨hm, fun n => ?_, fun n => by simp⟩
  have hr := Nat.mod_lt n hm
  change DeBruijnAdj (c (i + m - n % m)) (c (i + m - (n + 1) % m))
  rcases succ_mod_cases n hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2]
    have := hadj (i + m - (n % m + 1)) (by omega) (by omega)
    rwa [show i + m - (n % m + 1) + 1 = i + m - n % m by omega] at this
  · rw [h2, Nat.sub_zero, hrep, show i + m - n % m = i + 1 by omega]
    exact hadj i le_rfl (by omega)

private theorem IsDecyclingSet.false_of_avoid {M : Set (Fin k → Fin σ)} (hM : IsDecyclingSet M)
    {m : ℕ} {c : ℕ → Fin k → Fin σ} (hc : IsClosedWalk m c) (hav : ∀ n, c n ∉ M) : False := by
  obtain ⟨j, -, hj⟩ := hM m c hc
  exact hav j hj

/- An infinite forward walk meets every decycling set. -/
private theorem IsDecyclingSet.exists_mem_of_forall {M : Set (Fin k → Fin σ)}
    (hM : IsDecyclingSet M) {c : ℕ → Fin k → Fin σ} (hadj : ∀ n, DeBruijnAdj (c n) (c (n + 1))) :
    ∃ n, c n ∈ M := by
  by_contra hno
  push Not at hno
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite c
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact IsDecyclingSet.false_of_avoid hM (isClosedWalk_of_segment (i := i) (m := j - i)
      (by omega) (fun n _ _ => hadj n) (by rw [show i + (j - i) = j by omega, heq]))
      (fun n => hno _)
  · exact IsDecyclingSet.false_of_avoid hM (isClosedWalk_of_segment (i := j) (m := i - j)
      (by omega) (fun n _ _ => hadj n) (by rw [show j + (i - j) = i by omega, heq]))
      (fun n => hno _)

/- An infinite backward walk meets every decycling set. -/
private theorem IsDecyclingSet.exists_mem_of_forall_rev {M : Set (Fin k → Fin σ)}
    (hM : IsDecyclingSet M) {c : ℕ → Fin k → Fin σ} (hadj : ∀ n, DeBruijnAdj (c (n + 1)) (c n)) :
    ∃ n, c n ∈ M := by
  by_contra hno
  push Not at hno
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite c
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact IsDecyclingSet.false_of_avoid hM (isClosedWalk_of_segment_rev (i := i) (m := j - i)
      (by omega) (fun n _ _ => hadj n) (by rw [show i + (j - i) = j by omega, heq]))
      (fun n => hno _)
  · exact IsDecyclingSet.false_of_avoid hM (isClosedWalk_of_segment_rev (i := j) (m := i - j)
      (by omega) (fun n _ _ => hadj n) (by rw [show j + (i - j) = i by omega, heq]))
      (fun n => hno _)

/-! ### Proposition 1: existence of F-moves and RF-moves -/

/-- **A decycling set contains a right-companion set.** For $\sigma > 0$ and a decycling set `M`
of words `Fin (k + 1) → Fin σ` (`IsDecyclingSet M`), there is a word `f : Fin k → Fin σ` with
`rightCompanions f ⊆ M`, so the RF-move at `f` is valid in `M`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1, Proposition 1 and its
proof (stated there for an MDS; the proof uses only that `M` is decycling). -/
public theorem IsDecyclingSet.exists_rightCompanions_subset (hσ : 0 < σ)
    {M : Set (Fin (k + 1) → Fin σ)} (hM : IsDecyclingSet M) : ∃ f, rightCompanions f ⊆ M := by
  by_contra hno
  push Not at hno
  have hnext : ∀ x : Fin (k + 1) → Fin σ, ∃ y, DeBruijnAdj x y ∧ y ∉ M := by
    intro x
    obtain ⟨y, hy, hyM⟩ := Set.not_subset.1 (hno (Fin.tail x))
    exact ⟨y, deBruijnAdj_iff_mem_rightCompanions.2 hy, hyM⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x, x ∉ M := by
    obtain ⟨y, -, hyM⟩ := Set.not_subset.1 (hno fun _ => ⟨0, hσ⟩)
    exact ⟨y, hyM⟩
  let c : ℕ → Fin (k + 1) → Fin σ := fun n => Nat.rec x₀ (fun _ x => (hnext x).choose) n
  have hc : ∀ n, c n ∉ M := by
    intro n
    cases n with
    | zero => exact hx₀
    | succ n => exact (hnext (c n)).choose_spec.2
  obtain ⟨n, hn⟩ := IsDecyclingSet.exists_mem_of_forall hM (c := c)
    fun n => (hnext (c n)).choose_spec.1
  exact hc n hn

/-- **A decycling set contains a left-companion set.** For $\sigma > 0$ and a decycling set `M`
of words `Fin (k + 1) → Fin σ` (`IsDecyclingSet M`), there is a word `f : Fin k → Fin σ` with
`leftCompanions f ⊆ M`, so the F-move at `f` is valid in `M`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1, Proposition 1 and its
proof (edges traversed in the reverse direction). -/
public theorem IsDecyclingSet.exists_leftCompanions_subset (hσ : 0 < σ)
    {M : Set (Fin (k + 1) → Fin σ)} (hM : IsDecyclingSet M) : ∃ f, leftCompanions f ⊆ M := by
  by_contra hno
  push Not at hno
  have hprev : ∀ y : Fin (k + 1) → Fin σ, ∃ x, DeBruijnAdj x y ∧ x ∉ M := by
    intro y
    obtain ⟨x, hx, hxM⟩ := Set.not_subset.1 (hno (Fin.init y))
    exact ⟨x, deBruijnAdj_iff_mem_leftCompanions.2 hx, hxM⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x, x ∉ M := by
    obtain ⟨y, -, hyM⟩ := Set.not_subset.1 (hno fun _ => ⟨0, hσ⟩)
    exact ⟨y, hyM⟩
  let c : ℕ → Fin (k + 1) → Fin σ := fun n => Nat.rec x₀ (fun _ x => (hprev x).choose) n
  have hc : ∀ n, c n ∉ M := by
    intro n
    cases n with
    | zero => exact hx₀
    | succ n => exact (hprev (c n)).choose_spec.2
  obtain ⟨n, hn⟩ := IsDecyclingSet.exists_mem_of_forall_rev hM (c := c)
    fun n => (hprev (c n)).choose_spec.1
  exact hc n hn

/-- **Proposition 1 (existence of F-moves).** For $\sigma > 0$ and a minimum decycling set `M` of
words `Fin (k + 1) → Fin σ` (`IsMinimumDecyclingSet M`), there are words `f f' : Fin k → Fin σ`
with `leftCompanions f ⊆ M` and `rightCompanions f' ⊆ M`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1, Proposition 1 (the
hypothesis $\sigma > 0$ is a derived correction: for $\sigma = 0$ and $k \ge 1$ no word `f`
exists). -/
public theorem IsMinimumDecyclingSet.exists_leftCompanions_subset_and_rightCompanions_subset
    (hσ : 0 < σ) {M : Set (Fin (k + 1) → Fin σ)} (hM : IsMinimumDecyclingSet M) :
    (∃ f, leftCompanions f ⊆ M) ∧ ∃ f', rightCompanions f' ⊆ M :=
  ⟨IsDecyclingSet.exists_leftCompanions_subset hσ hM.1,
    IsDecyclingSet.exists_rightCompanions_subset hσ hM.1⟩

/-! ### Proposition 2: moves preserve minimum decycling sets -/

/-- **F-moves preserve decycling sets.** For a decycling set `M` of words
`Fin (k + 1) → Fin σ` (`IsDecyclingSet M`) and any word `f : Fin k → Fin σ`, the set `fMove f M`
is decycling.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1, proof of Proposition 2 (a
cycle through a left companion of `f` continues to a right companion of `f`; the proof needs
neither validity nor minimality). -/
public theorem IsDecyclingSet.fMove {M : Set (Fin (k + 1) → Fin σ)} (hM : IsDecyclingSet M)
    (f : Fin k → Fin σ) : IsDecyclingSet (fMove f M) := by
  intro m c hc
  by_contra hno
  push Not at hno
  have hall : ∀ n, c n ∉ DecyclingSetFMoves.fMove f M := fun n => by
    rw [IsClosedWalk.apply_mod hc n]
    exact hno _ (Nat.mod_lt _ hc.1)
  refine IsDecyclingSet.false_of_avoid hM hc fun n hn => hall n ?_
  by_cases hl : c n ∈ leftCompanions f
  · exfalso
    refine hall (n + 1) (Or.inr ?_)
    have hadj := deBruijnAdj_iff_mem_rightCompanions.1 (hc.2.1 n)
    rwa [mem_leftCompanions_iff.1 hl] at hadj
  · exact Or.inl ⟨hn, hl⟩

/-- **RF-moves preserve decycling sets.** For a decycling set `M` of words
`Fin (k + 1) → Fin σ` (`IsDecyclingSet M`) and any word `f : Fin k → Fin σ`, the set `rfMove f M`
is decycling.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1 (an analogous statement
holds for RF-moves). -/
public theorem IsDecyclingSet.rfMove {M : Set (Fin (k + 1) → Fin σ)} (hM : IsDecyclingSet M)
    (f : Fin k → Fin σ) : IsDecyclingSet (rfMove f M) := by
  intro m c hc
  by_contra hno
  push Not at hno
  have hall : ∀ n, c n ∉ DecyclingSetFMoves.rfMove f M := fun n => by
    rw [IsClosedWalk.apply_mod hc n]
    exact hno _ (Nat.mod_lt _ hc.1)
  refine IsDecyclingSet.false_of_avoid hM hc fun n hn => hall n ?_
  by_cases hr : c n ∈ rightCompanions f
  · exfalso
    have hadj := hc.2.1 (n + m - 1)
    rw [show n + m - 1 + 1 = n + m by have := hc.1; omega, hc.2.2] at hadj
    refine hall (n + m - 1) (Or.inr ?_)
    have := deBruijnAdj_iff_mem_leftCompanions.1 hadj
    rwa [mem_rightCompanions_iff.1 hr] at this
  · exact Or.inl ⟨hn, hr⟩

/- Exchanging the members of `B` outside `M` for distinct members of `M ∩ A` does not grow `M`. -/
private theorem ncard_exchange_le {W : Type*} [Finite W] {M A B : Set W} (p : W → W)
    (hp : ∀ y ∈ B, y ∉ M → p y ∈ M ∧ p y ∈ A)
    (hinj : ∀ y₁ ∈ B, ∀ y₂ ∈ B, y₁ ∉ M → y₂ ∉ M → p y₁ = p y₂ → y₁ = y₂)
    (hdisj : ∀ y ∈ B, y ∉ M → ∀ z ∈ B, z ∈ M → p y ≠ z) :
    ((M \ A) ∪ B).ncard ≤ M.ncard := by
  classical
  let g : W → W := fun y => if y ∈ B ∧ y ∉ M then p y else y
  refine Set.ncard_le_ncard_of_injOn g ?_ ?_ (Set.toFinite _)
  · rintro y (⟨hyM, -⟩ | hyB)
    · dsimp only [g]
      split_ifs with h
      · exact absurd hyM h.2
      · exact hyM
    · dsimp only [g]
      split_ifs with h
      · exact (hp y h.1 h.2).1
      · by_contra hyM
        exact h ⟨hyB, hyM⟩
  · intro y₁ hy₁ y₂ hy₂ heq
    dsimp only [g] at heq
    split_ifs at heq with h₁ h₂ h₂
    · exact hinj y₁ h₁.1 y₂ h₂.1 h₁.2 h₂.2 heq
    · exfalso
      rcases hy₂ with ⟨-, hy₂A⟩ | hy₂B
      · exact hy₂A (heq ▸ (hp y₁ h₁.1 h₁.2).2)
      · exact hdisj y₁ h₁.1 h₁.2 y₂ hy₂B (by tauto) heq
    · exfalso
      rcases hy₁ with ⟨-, hy₁A⟩ | hy₁B
      · exact hy₁A (heq ▸ (hp y₂ h₂.1 h₂.2).2)
      · exact hdisj y₂ h₂.1 h₂.2 y₁ hy₁B (by tauto) heq.symm
    · exact heq

/-- **An F-move or I-move does not grow a set.** For a word `f : Fin k → Fin σ` and a set `M` of
words `Fin (k + 1) → Fin σ` such that every letter `a` has `Fin.cons a f ∈ M` or
`Fin.snoc f a ∈ M`, `(fMove f M).ncard ≤ M.ncard`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1 and Supplementary Material
Section 2 (each move carries the pebble of $af$ to $fa$ along its pure cycling register). -/
public theorem ncard_fMove_le {f : Fin k → Fin σ} {M : Set (Fin (k + 1) → Fin σ)}
    (hcov : ∀ a, (Fin.cons a f : Fin (k + 1) → Fin σ) ∈ M ∨
      (Fin.snoc f a : Fin (k + 1) → Fin σ) ∈ M) :
    (fMove f M).ncard ≤ M.ncard := by
  refine ncard_exchange_le (fun y => (Fin.cons (y (Fin.last k)) f : Fin (k + 1) → Fin σ)) ?_ ?_ ?_
  · rintro y ⟨a, rfl⟩ hy
    dsimp only at hy ⊢
    rw [Fin.snoc_last]
    exact ⟨(hcov a).resolve_right hy, a, rfl⟩
  · rintro y₁ ⟨a, rfl⟩ y₂ ⟨b, rfl⟩ - - h
    dsimp only at h ⊢
    rw [Fin.snoc_last, Fin.snoc_last] at h
    rw [show a = b from by simpa using congrFun h 0]
  · rintro y ⟨a, rfl⟩ hy z ⟨b, rfl⟩ hz h
    dsimp only at hy hz h
    rw [Fin.snoc_last] at h
    obtain ⟨-, rfl⟩ := cons_eq_snoc_iff.1 h
    exact hy hz

/-- **An RF-move does not grow a set covering the companions.** For a word `f : Fin k → Fin σ`
and a set `M` of words `Fin (k + 1) → Fin σ` such that every letter `a` has `Fin.cons a f ∈ M` or
`Fin.snoc f a ∈ M`, `(rfMove f M).ncard ≤ M.ncard`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1 (RF-moves). -/
public theorem ncard_rfMove_le {f : Fin k → Fin σ} {M : Set (Fin (k + 1) → Fin σ)}
    (hcov : ∀ a, (Fin.cons a f : Fin (k + 1) → Fin σ) ∈ M ∨
      (Fin.snoc f a : Fin (k + 1) → Fin σ) ∈ M) :
    (rfMove f M).ncard ≤ M.ncard := by
  refine ncard_exchange_le (fun y => (Fin.snoc f (y 0) : Fin (k + 1) → Fin σ)) ?_ ?_ ?_
  · rintro y ⟨a, rfl⟩ hy
    dsimp only at hy ⊢
    rw [Fin.cons_zero]
    exact ⟨(hcov a).resolve_left hy, a, rfl⟩
  · rintro y₁ ⟨a, rfl⟩ y₂ ⟨b, rfl⟩ - - h
    dsimp only at h ⊢
    rw [Fin.cons_zero, Fin.cons_zero] at h
    rw [show a = b from by simpa using congrFun h (Fin.last k)]
  · rintro y ⟨a, rfl⟩ hy z ⟨b, rfl⟩ hz h
    dsimp only at hy hz h
    rw [Fin.cons_zero] at h
    obtain ⟨-, rfl⟩ := cons_eq_snoc_iff.1 h.symm
    exact hy hz

/-- **Covering F-moves preserve minimum decycling sets.** For a minimum decycling set `M` of words
`Fin (k + 1) → Fin σ` (`IsMinimumDecyclingSet M`) and a word `f : Fin k → Fin σ` such that every
letter `a` has `Fin.cons a f ∈ M` or `Fin.snoc f a ∈ M`, the set `fMove f M` is a minimum
decycling set.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1, Proposition 2, and Section
4.2 (the same argument for I-moves). -/
public theorem IsMinimumDecyclingSet.fMove_of_forall {M : Set (Fin (k + 1) → Fin σ)}
    (hM : IsMinimumDecyclingSet M) {f : Fin k → Fin σ}
    (hcov : ∀ a, (Fin.cons a f : Fin (k + 1) → Fin σ) ∈ M ∨
      (Fin.snoc f a : Fin (k + 1) → Fin σ) ∈ M) :
    IsMinimumDecyclingSet (DecyclingSetFMoves.fMove f M) :=
  ⟨IsDecyclingSet.fMove hM.1 f, fun D hD => (ncard_fMove_le hcov).trans (hM.2 D hD)⟩

/-- **Proposition 2 (F-moves preserve minimum decycling sets).** For a minimum decycling set `M`
of words `Fin (k + 1) → Fin σ` (`IsMinimumDecyclingSet M`) and a word `f : Fin k → Fin σ` with
`leftCompanions f ⊆ M`, the set `fMove f M` is a minimum decycling set.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1, Proposition 2. -/
public theorem IsMinimumDecyclingSet.fMove {M : Set (Fin (k + 1) → Fin σ)}
    (hM : IsMinimumDecyclingSet M) {f : Fin k → Fin σ} (hf : leftCompanions f ⊆ M) :
    IsMinimumDecyclingSet (DecyclingSetFMoves.fMove f M) :=
  IsMinimumDecyclingSet.fMove_of_forall hM fun a => Or.inl (hf ⟨a, rfl⟩)

/-- **I-moves preserve minimum decycling sets.** For a minimum decycling set `M` of words
`Fin (k + 1) → Fin σ` (`IsMinimumDecyclingSet M`) and a word `f : Fin k → Fin σ` with a valid
I-move (`IsValidIMove f M`), the set `fMove f M` is a minimum decycling set.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.2 (applying a valid I-move to
an MDS gives an MDS). -/
public theorem IsMinimumDecyclingSet.fMove_of_isValidIMove {M : Set (Fin (k + 1) → Fin σ)}
    (hM : IsMinimumDecyclingSet M) {f : Fin k → Fin σ} (h : IsValidIMove f M) :
    IsMinimumDecyclingSet (DecyclingSetFMoves.fMove f M) :=
  IsMinimumDecyclingSet.fMove_of_forall hM h.1

/-- **RF-moves preserve minimum decycling sets.** For a minimum decycling set `M` of words
`Fin (k + 1) → Fin σ` (`IsMinimumDecyclingSet M`) and a word `f : Fin k → Fin σ` with
`rightCompanions f ⊆ M`, the set `rfMove f M` is a minimum decycling set.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1 (an analogous statement
holds for RF-moves). -/
public theorem IsMinimumDecyclingSet.rfMove {M : Set (Fin (k + 1) → Fin σ)}
    (hM : IsMinimumDecyclingSet M) {f : Fin k → Fin σ} (hf : rightCompanions f ⊆ M) :
    IsMinimumDecyclingSet (DecyclingSetFMoves.rfMove f M) :=
  ⟨IsDecyclingSet.rfMove hM.1 f, fun D hD =>
    (ncard_rfMove_le fun a => Or.inr (hf ⟨a, rfl⟩)).trans (hM.2 D hD)⟩

/-- **The RF-move undoes the F-move.** For a minimum decycling set `M` of words
`Fin (k + 1) → Fin σ` (`IsMinimumDecyclingSet M`) and a word `f : Fin k → Fin σ` with
`leftCompanions f ⊆ M`, `rfMove f (fMove f M) = M`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1 ($f^r f M = M$). -/
public theorem rfMove_fMove {M : Set (Fin (k + 1) → Fin σ)} (hM : IsMinimumDecyclingSet M)
    {f : Fin k → Fin σ} (hf : leftCompanions f ⊆ M) : rfMove f (fMove f M) = M := by
  ext y
  simp only [rfMove, fMove, Set.mem_union, Set.mem_sdiff]
  constructor
  · rintro (⟨(⟨hyM, -⟩ | hyr), hyr'⟩ | hyl)
    · exact hyM
    · exact absurd hyr hyr'
    · exact hf hyl
  · intro hyM
    by_cases hyl : y ∈ leftCompanions f
    · exact Or.inr hyl
    · refine Or.inl ⟨Or.inl ⟨hyM, hyl⟩, fun hyr => hyl ?_⟩
      obtain ⟨b, rfl⟩ := hyr
      have hb : (Fin.cons b f : Fin (k + 1) → Fin σ) ∈ M := hf ⟨b, rfl⟩
      rw [IsMinimumDecyclingSet.eq_of_mem_tupleRotationOrbit hM hb hyM
        (snoc_mem_tupleRotationOrbit_cons f b)]
      exact ⟨b, rfl⟩

/-- **The F-move undoes the RF-move.** For a minimum decycling set `M` of words
`Fin (k + 1) → Fin σ` (`IsMinimumDecyclingSet M`) and a word `f : Fin k → Fin σ` with
`rightCompanions f ⊆ M`, `fMove f (rfMove f M) = M`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1 ($f f^r M = M$). -/
public theorem fMove_rfMove {M : Set (Fin (k + 1) → Fin σ)} (hM : IsMinimumDecyclingSet M)
    {f : Fin k → Fin σ} (hf : rightCompanions f ⊆ M) : fMove f (rfMove f M) = M := by
  ext y
  simp only [rfMove, fMove, Set.mem_union, Set.mem_sdiff]
  constructor
  · rintro (⟨(⟨hyM, -⟩ | hyl), hyl'⟩ | hyr)
    · exact hyM
    · exact absurd hyl hyl'
    · exact hf hyr
  · intro hyM
    by_cases hyr : y ∈ rightCompanions f
    · exact Or.inr hyr
    · refine Or.inl ⟨Or.inl ⟨hyM, hyr⟩, fun hyl => hyr ?_⟩
      obtain ⟨b, rfl⟩ := hyl
      have hb : (Fin.snoc f b : Fin (k + 1) → Fin σ) ∈ M := hf ⟨b, rfl⟩
      rw [← IsMinimumDecyclingSet.eq_of_mem_tupleRotationOrbit hM hyM hb
        (snoc_mem_tupleRotationOrbit_cons f b)]
      exact ⟨b, rfl⟩

/-! ### Lemma 1: F-moves at different words commute -/

/-- **Lemma 1 (commutativity of F-moves).** For a minimum decycling set `M` of words
`Fin (k + 1) → Fin σ` (`IsMinimumDecyclingSet M`) and words `f₁ f₂ : Fin k → Fin σ` with
`f₁ ≠ f₂`, `leftCompanions f₁ ⊆ M` and `leftCompanions f₂ ⊆ M`, the F-move at `f₁` is valid in
`fMove f₂ M`, the F-move at `f₂` is valid in `fMove f₁ M`, and
`fMove f₁ (fMove f₂ M) = fMove f₂ (fMove f₁ M)`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Supplementary Material Section 2,
Lemma 1 (the hypothesis `f₁ ≠ f₂` is derived: the source states the lemma for any two valid
F-moves, and for `f₁ = f₂` the move need not stay valid). -/
public theorem fMove_comm {M : Set (Fin (k + 1) → Fin σ)} (hM : IsMinimumDecyclingSet M)
    {f₁ f₂ : Fin k → Fin σ} (hne : f₁ ≠ f₂) (h₁ : leftCompanions f₁ ⊆ M)
    (h₂ : leftCompanions f₂ ⊆ M) :
    leftCompanions f₁ ⊆ fMove f₂ M ∧ leftCompanions f₂ ⊆ fMove f₁ M ∧
      fMove f₁ (fMove f₂ M) = fMove f₂ (fMove f₁ M) := by
  have hll : ∀ {g₁ g₂ : Fin k → Fin σ}, g₁ ≠ g₂ → ∀ y, y ∈ leftCompanions g₁ →
      y ∉ leftCompanions g₂ := by
    intro g₁ g₂ hg y hy₁ hy₂
    exact hg ((mem_leftCompanions_iff.1 hy₁).symm.trans (mem_leftCompanions_iff.1 hy₂))
  have hrl : ∀ {g₁ g₂ : Fin k → Fin σ}, g₁ ≠ g₂ → leftCompanions g₁ ⊆ M →
      leftCompanions g₂ ⊆ M → ∀ y, y ∈ rightCompanions g₂ → y ∉ leftCompanions g₁ := by
    intro g₁ g₂ hg hg₁ hg₂ y hyr hyl
    obtain ⟨b, rfl⟩ := hyr
    have hb : (Fin.cons b g₂ : Fin (k + 1) → Fin σ) ∈ M := hg₂ ⟨b, rfl⟩
    have heq := IsMinimumDecyclingSet.eq_of_mem_tupleRotationOrbit hM hb (hg₁ hyl)
      (snoc_mem_tupleRotationOrbit_cons g₂ b)
    rw [heq] at hyl
    exact hll hg _ hyl ⟨b, rfl⟩
  refine ⟨fun y hy => Or.inl ⟨h₁ hy, hll hne y hy⟩,
    fun y hy => Or.inl ⟨h₂ hy, hll (Ne.symm hne) y hy⟩, ?_⟩
  ext y
  have e₁ := hrl hne h₁ h₂ y
  have e₂ := hrl (Ne.symm hne) h₂ h₁ y
  simp only [DecyclingSetFMoves.fMove, Set.mem_union, Set.mem_sdiff]
  tauto

/-! ### Window guarantee and remaining path length -/

/-- **Walks that avoid a decycling set repeat no vertex.** For a decycling set `M` of words
`Fin k → Fin σ` (`IsDecyclingSet M`) and a walk `v : Fin l → Fin k → Fin σ` of the de Bruijn graph
(`IsDeBruijnWalk v`) with `v i ∉ M` for every `i`, the map `v` is injective, so the walk is a path.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 5.2 (the graph left after
removing `M` is a DAG). -/
public theorem IsDecyclingSet.injective_of_forall_not_mem {M : Set (Fin k → Fin σ)}
    (hM : IsDecyclingSet M) {l : ℕ} {v : Fin l → Fin k → Fin σ} (hv : IsDeBruijnWalk v)
    (hav : ∀ i, v i ∉ M) : Function.Injective v := by
  have key : ∀ i j : Fin l, (i : ℕ) < j → v i ≠ v j := by
    intro i j hij heq
    let c : ℕ → Fin k → Fin σ := fun n => v ⟨min n (l - 1), by have := j.2; omega⟩
    have hc : ∀ n (hn : n < l), c n = v ⟨n, hn⟩ :=
      fun n hn => congrArg v (Fin.ext (Nat.min_eq_left (by omega)))
    have hj := j.2
    refine IsDecyclingSet.false_of_avoid hM (isClosedWalk_of_segment (c := c) (i := i)
      (m := j - i) (by omega) (fun n h₁ h₂ => ?_) ?_) (fun n => hav _)
    · rw [hc n (by omega), hc (n + 1) (by omega)]
      exact hv n (by omega)
    · rw [hc _ (by omega), hc _ i.2]
      have e1 : (⟨(i : ℕ) + (j - i), by omega⟩ : Fin l) = j := Fin.ext (by simp only; omega)
      rw [e1]
      exact heq.symm
  intro i j heq
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · exact key i j h heq
  · exact key j i h heq.symm

/-- **Window guarantee if and only if decycling.** A set `M` of words `Fin k → Fin σ` is decycling
(`IsDecyclingSet M`) if and only if there is a number `l` such that every walk of `l` vertices of
the de Bruijn graph meets `M` (`HitsWalks M l`), that is, selecting the words of `M` gives a
window guarantee.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 1 (a sketching method with a
window guarantee selects $k$-mers from a decycling set, and the indicator function of a decycling
set defines a context-free sketching method with a window guarantee). -/
public theorem isDecyclingSet_iff_exists_hitsWalks {M : Set (Fin k → Fin σ)} :
    IsDecyclingSet M ↔ ∃ l, HitsWalks M l := by
  constructor
  · intro hM
    refine ⟨Fintype.card (Fin k → Fin σ) + 1, fun v hv => ?_⟩
    by_contra hno
    push Not at hno
    have := Fintype.card_le_of_injective v
      (IsDecyclingSet.injective_of_forall_not_mem hM hv hno)
    simp at this
  · rintro ⟨l, hl⟩ m c hc
    by_contra hno
    push Not at hno
    obtain ⟨i, hi⟩ := hl (fun i : Fin l => c i) fun i _ => hc.2.1 i
    rw [IsClosedWalk.apply_mod hc] at hi
    exact hno _ (Nat.mod_lt _ hc.1) hi

private theorem not_hitsWalks_zero (M : Set (Fin k → Fin σ)) : ¬ HitsWalks M 0 := by
  intro h
  obtain ⟨i, -⟩ := h Fin.elim0 fun i h => by omega
  exact i.elim0

private theorem bddAbove_setOf_not_hitsWalks {M : Set (Fin k → Fin σ)} (hM : IsDecyclingSet M) :
    BddAbove {l | ¬ HitsWalks M l} := by
  obtain ⟨L, hL⟩ := isDecyclingSet_iff_exists_hitsWalks.1 hM
  refine ⟨L, fun l hl => ?_⟩
  by_contra h
  push Not at h
  exact hl (HitsWalks.mono hL h.le)

/-- **The remaining path length is the exact window.** For a decycling set `M` of words
`Fin k → Fin σ` (`IsDecyclingSet M`) and a number `l`, every walk of `l` vertices of the de Bruijn
graph meets `M` (`HitsWalks M l`) if and only if `remainingPathLength M < l`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 5.2 (the remaining path length
is the window guarantee of the scheme that selects the $k$-mers of `M`). -/
public theorem IsDecyclingSet.hitsWalks_iff_remainingPathLength_lt {M : Set (Fin k → Fin σ)}
    (hM : IsDecyclingSet M) {l : ℕ} : HitsWalks M l ↔ remainingPathLength M < l := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact Nat.sSup_mem ⟨0, not_hitsWalks_zero M⟩ (bddAbove_setOf_not_hitsWalks hM)
      (HitsWalks.mono h h')
  · intro h
    by_contra h'
    have := le_csSup (bddAbove_setOf_not_hitsWalks hM) h'
    exact absurd h (not_lt.2 this)

private theorem le_remainingPathLength {M : Set (Fin k → Fin σ)} (hM : IsDecyclingSet M) {l : ℕ}
    {v : Fin l → Fin k → Fin σ} (hv : IsDeBruijnWalk v) (hav : ∀ i, v i ∉ M) :
    l ≤ remainingPathLength M := by
  by_contra h
  push Not at h
  obtain ⟨i, hi⟩ := (IsDecyclingSet.hitsWalks_iff_remainingPathLength_lt hM).2 h v hv
  exact hav i hi

private theorem exists_walk_remainingPathLength {M : Set (Fin k → Fin σ)}
    (hM : IsDecyclingSet M) :
    ∃ v : Fin (remainingPathLength M) → Fin k → Fin σ, IsDeBruijnWalk v ∧ ∀ i, v i ∉ M := by
  have h := mt (IsDecyclingSet.hitsWalks_iff_remainingPathLength_lt hM).1 (lt_irrefl _)
  unfold HitsWalks at h
  push Not at h
  exact h

private theorem le_of_init {M : Set (Fin k → Fin σ)} (hM : IsDecyclingSet M) {n : ℕ}
    {v : Fin (n + 1) → Fin k → Fin σ} (hv : IsDeBruijnWalk v) (h : ∀ i : Fin n, v i.castSucc ∉ M) :
    n ≤ remainingPathLength M :=
  le_remainingPathLength hM (v := fun i : Fin n => v i.castSucc)
    (fun i hi => hv i (by omega)) h

private theorem le_of_tail {M : Set (Fin k → Fin σ)} (hM : IsDecyclingSet M) {n : ℕ}
    {v : Fin (n + 1) → Fin k → Fin σ} (hv : IsDeBruijnWalk v) (h : ∀ i : Fin n, v i.succ ∉ M) :
    n ≤ remainingPathLength M :=
  le_remainingPathLength hM (v := fun i : Fin n => v i.succ)
    (fun i hi => hv (i + 1) (by omega)) h

private theorem arc_castSucc_succ {n : ℕ} {v : Fin (n + 1) → Fin k → Fin σ}
    (hv : IsDeBruijnWalk v) (i : Fin n) : DeBruijnAdj (v i.castSucc) (v i.succ) :=
  hv i (by omega)

/-! ### Proposition 7: effect of a move on the remaining path length -/

/-- **An F-move raises the remaining path length by at most one.** For a decycling set `M` of
words `Fin (k + 1) → Fin σ` (`IsDecyclingSet M`) and any word `f : Fin k → Fin σ`,
`remainingPathLength (fMove f M) ≤ remainingPathLength M + 1`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 5.2, Proposition 7 and its
proof (a path avoiding $fM$ can use a left companion of `f` only as its last vertex). -/
public theorem remainingPathLength_fMove_le {M : Set (Fin (k + 1) → Fin σ)}
    (hM : IsDecyclingSet M) (f : Fin k → Fin σ) :
    remainingPathLength (fMove f M) ≤ remainingPathLength M + 1 := by
  have key : ∀ l (v : Fin l → Fin (k + 1) → Fin σ), IsDeBruijnWalk v →
      (∀ i, v i ∉ fMove f M) → l ≤ remainingPathLength M + 1 := by
    intro l v hv hav
    cases l with
    | zero => omega
    | succ n =>
      refine Nat.succ_le_succ (le_of_init hM hv fun i hi => ?_)
      by_cases hl : v i.castSucc ∈ leftCompanions f
      · refine hav i.succ (Or.inr ?_)
        have := deBruijnAdj_iff_mem_rightCompanions.1 (arc_castSucc_succ hv i)
        rwa [mem_leftCompanions_iff.1 hl] at this
      · exact hav _ (Or.inl ⟨hi, hl⟩)
  obtain ⟨v, hv, hav⟩ := exists_walk_remainingPathLength (IsDecyclingSet.fMove hM f)
  exact key _ v hv hav

/-- **A valid F-move lowers the remaining path length by at most one.** For a decycling set `M`
of words `Fin (k + 1) → Fin σ` (`IsDecyclingSet M`) and a word `f : Fin k → Fin σ` with
`leftCompanions f ⊆ M`, `remainingPathLength M ≤ remainingPathLength (fMove f M) + 1`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 5.2, Proposition 7 and its
proof (a path avoiding `M` can use a right companion of `f` only as its first vertex). -/
public theorem remainingPathLength_le_fMove {M : Set (Fin (k + 1) → Fin σ)}
    (hM : IsDecyclingSet M) {f : Fin k → Fin σ} (hf : leftCompanions f ⊆ M) :
    remainingPathLength M ≤ remainingPathLength (fMove f M) + 1 := by
  have key : ∀ l (v : Fin l → Fin (k + 1) → Fin σ), IsDeBruijnWalk v →
      (∀ i, v i ∉ M) → l ≤ remainingPathLength (fMove f M) + 1 := by
    intro l v hv hav
    cases l with
    | zero => omega
    | succ n =>
      refine Nat.succ_le_succ (le_of_tail (IsDecyclingSet.fMove hM f) hv fun i hi => ?_)
      rcases hi with ⟨hiM, -⟩ | hir
      · exact hav _ hiM
      · have := deBruijnAdj_iff_mem_leftCompanions.1 (arc_castSucc_succ hv i)
        rw [mem_rightCompanions_iff.1 hir] at this
        exact hav _ (hf this)
  obtain ⟨v, hv, hav⟩ := exists_walk_remainingPathLength hM
  exact key _ v hv hav

/-- **An RF-move raises the remaining path length by at most one.** For a decycling set `M` of
words `Fin (k + 1) → Fin σ` (`IsDecyclingSet M`) and any word `f : Fin k → Fin σ`,
`remainingPathLength (rfMove f M) ≤ remainingPathLength M + 1`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 5.2, Proposition 7 and its
proof (the same argument applies to an RF-move). -/
public theorem remainingPathLength_rfMove_le {M : Set (Fin (k + 1) → Fin σ)}
    (hM : IsDecyclingSet M) (f : Fin k → Fin σ) :
    remainingPathLength (rfMove f M) ≤ remainingPathLength M + 1 := by
  have key : ∀ l (v : Fin l → Fin (k + 1) → Fin σ), IsDeBruijnWalk v →
      (∀ i, v i ∉ rfMove f M) → l ≤ remainingPathLength M + 1 := by
    intro l v hv hav
    cases l with
    | zero => omega
    | succ n =>
      refine Nat.succ_le_succ (le_of_tail hM hv fun i hi => ?_)
      by_cases hr : v i.succ ∈ rightCompanions f
      · refine hav i.castSucc (Or.inr ?_)
        have := deBruijnAdj_iff_mem_leftCompanions.1 (arc_castSucc_succ hv i)
        rwa [mem_rightCompanions_iff.1 hr] at this
      · exact hav _ (Or.inl ⟨hi, hr⟩)
  obtain ⟨v, hv, hav⟩ := exists_walk_remainingPathLength (IsDecyclingSet.rfMove hM f)
  exact key _ v hv hav

/-- **A valid RF-move lowers the remaining path length by at most one.** For a decycling set `M`
of words `Fin (k + 1) → Fin σ` (`IsDecyclingSet M`) and a word `f : Fin k → Fin σ` with
`rightCompanions f ⊆ M`, `remainingPathLength M ≤ remainingPathLength (rfMove f M) + 1`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 5.2, Proposition 7 and its
proof (the same argument applies to an RF-move). -/
public theorem remainingPathLength_le_rfMove {M : Set (Fin (k + 1) → Fin σ)}
    (hM : IsDecyclingSet M) {f : Fin k → Fin σ} (hf : rightCompanions f ⊆ M) :
    remainingPathLength M ≤ remainingPathLength (rfMove f M) + 1 := by
  have key : ∀ l (v : Fin l → Fin (k + 1) → Fin σ), IsDeBruijnWalk v →
      (∀ i, v i ∉ M) → l ≤ remainingPathLength (rfMove f M) + 1 := by
    intro l v hv hav
    cases l with
    | zero => omega
    | succ n =>
      refine Nat.succ_le_succ (le_of_init (IsDecyclingSet.rfMove hM f) hv fun i hi => ?_)
      rcases hi with ⟨hiM, -⟩ | hil
      · exact hav _ hiM
      · have := deBruijnAdj_iff_mem_rightCompanions.1 (arc_castSucc_succ hv i)
        rw [mem_leftCompanions_iff.1 hil] at this
        exact hav _ (hf this)
  obtain ⟨v, hv, hav⟩ := exists_walk_remainingPathLength hM
  exact key _ v hv hav

/-- **How far an I-move can lower the remaining path length.** For a decycling set `M` of words
`Fin (k + 1) → Fin σ` (`IsDecyclingSet M`), a word `f : Fin k → Fin σ` and a number `r` with
`(rightCompanions f \ M).ncard ≤ r` (the move `fMove f M` adds at most `r` right companions),
`remainingPathLength M ≤ (r + 1) * remainingPathLength (fMove f M) + r`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 5.2, Proposition 7 and its
proof (a longest path is broken at the added right companions; the bound for general `r` is
derived, the source's argument breaks the path once). -/
public theorem remainingPathLength_le_fMove_of_ncard_le {M : Set (Fin (k + 1) → Fin σ)}
    (hM : IsDecyclingSet M) (f : Fin k → Fin σ) {r : ℕ}
    (hr : (rightCompanions f \ M).ncard ≤ r) :
    remainingPathLength M ≤ (r + 1) * remainingPathLength (fMove f M) + r := by
  set L := remainingPathLength (fMove f M) with hL
  have hfM := IsDecyclingSet.fMove hM f
  have base : ∀ l (v : Fin l → Fin (k + 1) → Fin σ), IsDeBruijnWalk v → (∀ i, v i ∉ M) →
      (∀ i, v i ∉ rightCompanions f) → l ≤ L := by
    intro l v hv hav hr'
    exact le_remainingPathLength hfM hv fun i hi => hi.elim (fun h => hav i h.1) (hr' i)
  have key : ∀ t (T : Set (Fin (k + 1) → Fin σ)), T.ncard ≤ t →
      ∀ l (v : Fin l → Fin (k + 1) → Fin σ), IsDeBruijnWalk v → (∀ i, v i ∉ M) →
        (∀ i, v i ∈ rightCompanions f → v i ∈ T) → l ≤ (t + 1) * L + t := by
    intro t
    induction t with
    | zero =>
      intro T hT l v hv hav hT'
      have hT0 : T = ∅ := (Set.ncard_eq_zero (Set.toFinite T)).1 (by omega)
      have := base l v hv hav fun i hi => by simpa [hT0] using hT' i hi
      simpa using this
    | succ t ih =>
      intro T hT l v hv hav hT'
      by_cases hS : ∃ n, ∃ hn : n < l, v ⟨n, hn⟩ ∈ rightCompanions f
      · classical
        let p := Nat.find hS
        obtain ⟨hp, hpS⟩ := Nat.find_spec hS
        have hmin : ∀ n (hn : n < p), v ⟨n, by omega⟩ ∉ rightCompanions f :=
          fun n hn h => Nat.find_min hS hn ⟨_, h⟩
        have h₁ : p ≤ L := base p (fun j => v ⟨j, by omega⟩) (fun i hi => hv i (by omega))
          (fun i => hav _) (fun i => hmin i i.2)
        have hinj := IsDecyclingSet.injective_of_forall_not_mem hM hv hav
        have hT₁ : (T \ {v ⟨p, hp⟩}).ncard ≤ t := by
          rw [Set.ncard_sdiff_singleton_of_mem (hT' _ hpS)]
          omega
        have h₂ := ih (T \ {v ⟨p, hp⟩}) hT₁ (l - p - 1)
          (fun j => v ⟨p + 1 + j, by omega⟩) (fun i hi => by
            have := hv (p + 1 + i) (by omega)
            simpa only [Nat.add_assoc] using this)
          (fun i => hav _) (fun i hi => ⟨hT' _ hi, fun h => by
            have := hinj h
            simp only [Fin.mk.injEq] at this
            omega⟩)
        have hsum : l = p + 1 + (l - p - 1) := by omega
        rw [hsum]
        have : (t + 1 + 1) * L + (t + 1) = L + 1 + ((t + 1) * L + t) := by ring
        rw [this]
        omega
      · push Not at hS
        have := base l v hv hav fun i => hS i i.2
        nlinarith
  obtain ⟨v, hv, hav⟩ := exists_walk_remainingPathLength hM
  exact key r _ hr _ v hv hav fun i hi => ⟨hi, hav i⟩

/-- **Over a binary alphabet an I-move adds at most one right companion.** For a word
`f : Fin k → Fin 2` and a set `M` of words `Fin (k + 1) → Fin 2` with a valid I-move at `f`
(`IsValidIMove f M`), `(rightCompanions f \ M).ncard ≤ 1`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.2 (the binary I-moves $f|1$
and $f|2$ of Figure 1 c) and d)). -/
public theorem ncard_rightCompanions_sdiff_le_one {f : Fin k → Fin 2}
    {M : Set (Fin (k + 1) → Fin 2)} (h : IsValidIMove f M) :
    (rightCompanions f \ M).ncard ≤ 1 := by
  obtain ⟨hcov, hl, hr⟩ := h
  obtain ⟨-, ⟨b, rfl⟩, hb⟩ := Set.not_subset.1 hl
  obtain ⟨-, ⟨a, rfl⟩, ha⟩ := Set.not_subset.1 hr
  have hbM : (Fin.snoc f b : Fin (k + 1) → Fin 2) ∈ M := (hcov b).resolve_left hb
  have hab : a ≠ b := fun e => ha (e ▸ hbM)
  have hsub : rightCompanions f \ M ⊆ {(Fin.snoc f a : Fin (k + 1) → Fin 2)} := by
    rintro y ⟨⟨c, rfl⟩, hy⟩
    have hcb : c ≠ b := by
      rintro rfl
      exact hy hbM
    have hca : c = a := by
      have := Fin.val_ne_of_ne hab
      have := Fin.val_ne_of_ne hcb
      have := a.2
      have := b.2
      have := c.2
      exact Fin.ext (by omega)
    rw [hca]
    rfl
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_singleton _).le

/-- **An I-move over the binary alphabet keeps about half the remaining path length.** For a
decycling set `M` of words `Fin (k + 1) → Fin 2` (`IsDecyclingSet M`) and a word
`f : Fin k → Fin 2` with a valid I-move (`IsValidIMove f M`),
`remainingPathLength M ≤ 2 * remainingPathLength (fMove f M) + 1`.

Source: G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee
using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 5.2, Proposition 7 (an I-move
can decrease the remaining path length by half). -/
public theorem remainingPathLength_le_two_mul_fMove_add_one {M : Set (Fin (k + 1) → Fin 2)}
    (hM : IsDecyclingSet M) {f : Fin k → Fin 2} (h : IsValidIMove f M) :
    remainingPathLength M ≤ 2 * remainingPathLength (fMove f M) + 1 :=
  remainingPathLength_le_fMove_of_ncard_le hM f (ncard_rightCompanions_sdiff_le_one h)

end Domains.Biology.ComputationalBiology.DecyclingSetFMoves
