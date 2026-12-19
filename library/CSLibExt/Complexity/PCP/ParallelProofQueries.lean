/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.PCP.LocalTest
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Parallel PCP queries by transposing independent runs

The proof is one shared array, including when different query slots ask for the same address.
Rows of the query matrix describe single executions of a nonadaptive local test. Each column
becomes one lookup in a new proof, whose addresses and answers are tuples, and the repeated
verifier is again a `LocalTestWanted.LocalTest`. Only the coordinatewise lift of an ordinary
proof is guaranteed to have the same behavior as independent executions on that proof.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
joint draft, Definition 19.1, Remark 19.2 and Table 19.1, pp. 385–386,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The verifier is nonadaptive at a fixed
input, as required by the displayed query matrix. No parallel soundness estimate is assumed.
-/

public section

namespace ComplexityTheory.TupleProof

open Finset LocalTestWanted

/-- **Passing a local test is decidable.** For every local test $T$ and proof $\pi$, whether $T$
passes on $\pi$ at a seed is decided by evaluating its Boolean decision. -/
instance {P Γ R Q : Type*} (T : LocalTest P Γ R Q) (π : P → Γ) : DecidablePred (T.passes π) :=
  fun r ↦ inferInstanceAs (Decidable (T.decision r _ = true))

/-- **The transposed $k$-fold repetition of a local test.**
For a local test $T$ with proof positions $I$, alphabet $A$, seeds $R$ and query slots $Q$, the
repeated test has proof positions $I^k$, alphabet $A^k$, seeds $R^k$ and the same slots $Q$. On
seeds $(r_1,\ldots,r_k)$, slot $j$ queries the tuple address $(T.q(r_1,j),\ldots,T.q(r_k,j))$.
The decision on replies $v : Q\to A^k$ accepts exactly when for every run $i$ the base decision
of $r_i$ accepts the answers $j\mapsto v(j)_i$. With $k=0$ every decision accepts.

Source: Arora and Barak, 8 January 2007 draft, Definition 19.1, pp. 385–386,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the displayed transposition of the
query matrix. -/
@[expose] def repeated {I A R Q : Type*} (T : LocalTest I A R Q) (k : ℕ) :
    LocalTest (Fin k → I) (Fin k → A) (Fin k → R) Q where
  query := fun rsj ↦ fun u ↦ T.query (rsj.1 u, rsj.2)
  decision := fun rs v ↦ decide (∀ i, T.decision (rs i) (fun j ↦ v j i) = true)

/-- **Parallel query columns and their shared proof replies.**
For a local test $T$ with $q$ query slots, $k$ seeds and a tuple proof, list for each slot $j$,
in slot order, the tuple address queried by the repeated test at slot $j$ together with the
proof's reply at that address. Repeated addresses are listed once per slot.

Source: Arora and Barak, 8 January 2007 draft, Definition 19.1, pp. 385–386,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the displayed transposition of the
query matrix; the transcript records one proof answer per column. -/
@[expose] def transcript {I A R : Type*} {q k : ℕ} (T : LocalTest I A R (Fin q))
    (proof : (Fin k → I) → Fin k → A) (rs : Fin k → R) :
    List ((Fin k → I) × (Fin k → A)) := List.ofFn fun j ↦
  let address := (repeated T k).query (rs, j)
  (address, proof address)

/-- **Passing the repeated test.**
For a local test $T$, a tuple proof and seeds $(r_1,\ldots,r_k)$, the $k$-fold repeated test
passes exactly when for every run $i$ the base decision of $r_i$ accepts the answers
$j\mapsto$ ($i$-th coordinate of the proof's reply at $(T.q(r_1,j),\ldots,T.q(r_k,j))$).

Source: Arora and Barak, 8 January 2007 draft, Definition 19.1, p. 386,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This unfolds each row's check on values
read from one shared tuple proof, which need not be a product proof. -/
theorem repeated_passes_iff {I A R Q : Type*} {k : ℕ} (T : LocalTest I A R Q)
    (proof : (Fin k → I) → Fin k → A) (rs : Fin k → R) :
    (repeated T k).passes proof rs ↔
      ∀ i, T.decision (rs i) (fun j ↦ proof (fun u ↦ T.query (rs u, j)) i) = true := by
  simp [LocalTest.passes, repeated]

/-- **The coordinatewise proof gives exactly the product acceptance count.**
Let $T$ be a local test with finite positions $I$, alphabet $A$ and seeds $R$, and $q$ query
slots. For a fixed proof $p : I\to A$, use the tuple proof sending $(i_1,\ldots,i_k)$ to
$(p(i_1),\ldots,p(i_k))$. Exactly $a^k$ of the seed tuples in $R^k$ pass the $k$-fold repeated
test on it, where $a$ is the number of seeds on which $T$ passes on $p$. Every transcript has
length $q$, and there are $|I|^k$ tuple addresses and $|A|^k$ tuple symbols.

Source: Arora and Barak, 8 January 2007 draft, Definition 19.1, Remark 19.2 and Table 19.1,
p. 386, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives the lifted proof,
perfect completeness and parameter changes. The exact finite count uses independent tapes. -/
theorem lifted_count {I A R : Type*} [Fintype R] [Fintype I] [Fintype A] {q : ℕ} (k : ℕ)
    (T : LocalTest I A R (Fin q)) (p : I → A) :
    let lift := fun (u : Fin k → I) (i : Fin k) ↦ p (u i)
    (univ.filter (fun rs ↦ (repeated T k).passes lift rs)).card =
      (univ.filter (fun r ↦ T.passes p r)).card ^ k ∧
    (∀ rs, (transcript T lift rs).length = q) ∧
    Fintype.card (Fin k → I) = Fintype.card I ^ k ∧
    Fintype.card (Fin k → A) = Fintype.card A ^ k := by
  classical
  intro lift
  let good := univ.filter (fun r ↦ T.passes p r)
  have he : univ.filter (fun rs ↦ (repeated T k).passes lift rs) =
      Fintype.piFinset (fun _ : Fin k ↦ good) := by
    ext rs; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, good,
      repeated_passes_iff]
    rfl
  rw [he, Fintype.card_piFinset_const]; exact ⟨rfl, fun _ ↦ List.length_ofFn, by simp, by simp⟩

/-- **Perfect completeness transfers in both directions for positive repetition.**
Let $T$ be a local test and $k>0$. Some proof $p : I\to A$ makes $T$ pass on every seed if and
only if some tuple proof $(I^k\to A^k)$ makes the $k$-fold repeated test pass on every seed tuple.

Source: Arora and Barak, 8 January 2007 draft, Remark 19.2, p. 386,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The forward direction is the source's
perfect-completeness construction; the reverse is the diagonal restriction proved here. -/
theorem perfect_iff {I A R Q : Type*} {k : ℕ} (hk : 0 < k) (T : LocalTest I A R Q) :
    (∃ p : I → A, ∀ r, T.passes p r) ↔
    ∃ proof : (Fin k → I) → Fin k → A, ∀ rs, (repeated T k).passes proof rs := by
  -- Forward: the coordinatewise lift. Reverse: read the first coordinate at diagonal addresses
  -- and test diagonal seed tuples.
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨fun u i ↦ p (u i), fun rs ↦ (repeated_passes_iff ..).mpr (fun i ↦ hp (rs i))⟩
  · rintro ⟨p, hp⟩
    let i : Fin k := ⟨0, hk⟩
    exact ⟨fun a ↦ p (fun _ ↦ a) i, fun r ↦ (repeated_passes_iff ..).mp (hp (fun _ ↦ r)) i⟩

end ComplexityTheory.TupleProof
