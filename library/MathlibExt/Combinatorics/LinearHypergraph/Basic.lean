/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

/-!
# Finite linear hypergraphs and their proper edge colourings

A finite hypergraph on a vertex type `V` is a `Finset (Finset V)`: its elements are the edges.
This file fixes the vocabulary shared by the modules of the proof of the Erdős–Faber–Lovász
theorem (D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618).

## Main definitions

* `IsLinear H`: any two distinct edges of `H` share at most one vertex.
* `IsProperEdgeColoring H c`: `c` gives distinct colours to distinct edges of `H` that share a
  vertex.
* `EdgeColorable H k`: `H` admits a proper edge colouring with colours in `Fin k`.
* `degree H v`: the number of edges of `H` that contain `v`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph

variable {V : Type*} [DecidableEq V]

/-- **Linear hypergraph.** Let $V$ be a type and $H$ a finite hypergraph on $V$: a finite set of
finite subsets of $V$, its edges. Then $H$ is *linear* if any two distinct edges $e, f \in H$
satisfy $|e \cap f| \le 1$. Edges of every size are allowed, including the empty edge and one-vertex
edges.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Section 3)][kang2023efl]. -/
def IsLinear (H : Finset (Finset V)) : Prop :=
  ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ 1

/-- **Proper edge colouring.** Let $H$ be a finite hypergraph on a type $V$ and let $c$ map every
finite subset of $V$ to a colour. We call $c$ a *proper edge colouring* of $H$ if $c(e) \ne c(f)$
for all distinct edges $e, f \in H$ with $e \cap f \ne \emptyset$. Only the values of $c$ on the
edges of $H$ matter.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Section 3)][kang2023efl]. -/
def IsProperEdgeColoring {α : Type*} (H : Finset (Finset V)) (c : Finset V → α) : Prop :=
  ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).Nonempty → c e ≠ c f

/- **Edge colourability.** Let $H$ be a finite hypergraph on a type $V$ and $k \in \mathbb{N}$.
Then $H$ is *$k$-edge-colourable* if some map $c$ from the finite subsets of $V$ to
$[k] = \{0, \dots, k-1\}$ is a proper edge colouring of $H$. For $k \ge 1$ this says
$\chi'(H) \le k$. For $k = 0$ it never holds, not even for the empty hypergraph, because the
colouring must be defined on every finite subset of $V$ and $[0]$ is empty. -/
def EdgeColorable (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ c : Finset V → Fin k, IsProperEdgeColoring H c

/-- **Degree in a hypergraph.** Let $H$ be a finite hypergraph on a type $V$ and $v \in V$. The
degree $d_H(v)$ is the number of edges of $H$ that contain $v$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Section 3)][kang2023efl]. -/
def degree (H : Finset (Finset V)) (v : V) : ℕ :=
  (H.filter fun e => v ∈ e).card

-- A subhypergraph of a linear hypergraph is linear.
theorem IsLinear.mono {H H' : Finset (Finset V)} (h : IsLinear H) (hsub : H' ⊆ H) :
    IsLinear H' :=
  fun e he f hf hne => h e (hsub he) f (hsub hf) hne

-- A proper edge colouring of a hypergraph is a proper edge colouring of each of its
-- subhypergraphs.
theorem IsProperEdgeColoring.mono {α : Type*} {H H' : Finset (Finset V)} {c : Finset V → α}
    (h : IsProperEdgeColoring H c) (hsub : H' ⊆ H) : IsProperEdgeColoring H' c :=
  fun e he f hf hne hint => h e (hsub he) f (hsub hf) hne hint

-- A $k$-edge-colourable hypergraph is $m$-edge-colourable for every $m \ge k$.
theorem EdgeColorable.of_le {H : Finset (Finset V)} {k m : ℕ} (h : EdgeColorable H k)
    (hkm : k ≤ m) : EdgeColorable H m := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun e => Fin.castLE hkm (c e), fun e he f hf hne hint heq => ?_⟩
  exact hc e he f hf hne hint (Fin.castLE_injective hkm heq)

-- Edge colourability passes to subhypergraphs.
theorem EdgeColorable.mono {H H' : Finset (Finset V)} {k : ℕ} (h : EdgeColorable H k)
    (hsub : H' ⊆ H) : EdgeColorable H' k := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono hsub⟩

end MathlibExt.Combinatorics.LinearHypergraph
