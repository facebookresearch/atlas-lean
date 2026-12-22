/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# NP-hardness of de Bruijn superwalk with multiplicities

Theorem 2 of Kapun and Tsarev for the De Bruijn Superwalk with Multiplicities (DBSM) problem:
DBSM is NP-hard for every fixed alphabet size $|\Sigma| \ge 2$ and every positive order $k$
(`dbsmDec_npHard`).

The de Bruijn graph of order $k$ over $\Sigma$ has the $k$-mers over $\Sigma$ as vertices and
the $(k+1)$-mers as edges. A walk is recorded by the string it spells: a string $S$ over
$\Sigma$ of length at least $k$ traverses, in order, the $(k+1)$-mers spelled by its consecutive
windows (`traversedEdges`). An instance gives a list of reads, each itself a walk (a string of
length at least $k$), and a multiplicity $m(e) \in \mathbb{Z}_{\ge 0}$ in unary for every edge
$e$; edges are numbered $0, \dots, |\Sigma|^{k+1} - 1$ in least-significant-digit-first
base-$|\Sigma|$ numbering (`edgeCode`). The question is whether some walk traverses every edge
$e$ exactly $m(e)$ times and contains every read as a (contiguous) subwalk, i.e. as a substring
(`IsSolution`).

The decision problem is `dbsmDec σ k`: instances are decoded from bitstrings with the
repository's canonical `MetaMathlibExt.BitstringEncoding`; undecodable bitstrings, and bitstrings
decoding to malformed instances, are no-instances.

NP-hardness is `Cslib.Complexity.NPHard`: every decision problem in canonical NP has a
polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`) to the problem.
Membership in NP is not claimed. The source proves hardness by reduction from Common Superstring
with Multiplicities over the binary alphabet (Theorem 1 of the same paper).

## References

* E. Kapun and F. Tsarev, *De Bruijn superwalk with multiplicities problem is NP-hard*,
  BMC Bioinformatics 14 (Suppl 5) (2013), S7, <https://doi.org/10.1186/1471-2105-14-S5-S7>,
  PMCID PMC3622630: Theorem 2.
-/

@[expose] public section

namespace WantedExt.Biology.DeBruijnSuperwalkMultiplicitiesWanted

open MetaMathlibExt

/-- **Edges of the de Bruijn graph, by number.** In the de Bruijn graph of order $k$ over the
alphabet $\{0, \dots, \sigma - 1\}$, whose edges are the $(k+1)$-mers, `edgeCode σ k j` is the
$j$-th edge: the $(k+1)$-mer whose base-$\sigma$ value is $j$, least significant digit first.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, Theorem 2 (the de Bruijn graph of order $k$). -/
def edgeCode (σ k j : ℕ) : List ℕ :=
  (List.range (k + 1)).map (fun t => j / σ ^ t % σ)

/-- **Edges traversed by a walk.** The walk spelling the string $S$ in the de Bruijn graph of
order $k$ traverses, in order, the $(k+1)$-mer of each consecutive window of $S$: the window
starting at $i$ for $i = 0, \dots, |S| - k - 1$. A string shorter than $k$ spells no walk and
traverses nothing.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, Theorem 2. -/
def traversedEdges (S : List ℕ) (k : ℕ) : List (List ℕ) :=
  (List.range (S.length - k)).map (fun i => (S.drop i).take (k + 1))

/-- **Superwalks with multiplicities.** For an alphabet size $\sigma$ (the symbols
$0, \dots, \sigma - 1$), an order $k$, a list of reads and multiplicities $m : \mathbb{N} \to
\mathbb{N}$ indexed by edge number, a string $S$ is a solution when its symbols are below
$\sigma$, it has length at least $k$ (so it spells a walk), every read is a substring of $S$
(i.e. a contiguous subwalk), and every edge $j < \sigma^{k+1}$ is traversed exactly $m_j$ times.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, Theorem 2 (the de Bruijn superwalk with
multiplicities problem). -/
def IsSolution (σ k : ℕ) (reads : List (List ℕ)) (m : ℕ → ℕ) (S : List ℕ) : Prop :=
  (∀ c ∈ S, c < σ) ∧
    k ≤ S.length ∧
      (∀ r ∈ reads, r <:+: S) ∧
        ∀ j < σ ^ (k + 1), (traversedEdges S k).count (edgeCode σ k j) = m j

/-- **Encoded instances of the problem.** An instance is a pair of the list of reads (lists of
symbols) and the list of edge multiplicities written in unary: the entry at position $j$ is a
list of length $m_j$.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, Theorem 2. -/
abbrev Instance := List (List ℕ) × List (List Bool)

namespace Instance

/-- **Multiplicities of an instance.** The multiplicity $m_j$ of edge number $j$ is the length of
the entry at position $j$ of the list of multiplicities, and $0$ past its end.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, Theorem 2. -/
def mult (i : Instance) (j : ℕ) : ℕ := (i.2.getD j []).length

/-- **Well-formed instances.** Over the alphabet $\{0, \dots, \sigma - 1\}$ at order $k$, an
instance is well formed when every read is a walk (its symbols are below $\sigma$ and it has
length at least $k$), there is exactly one multiplicity per edge ($\sigma^{k+1}$ of them), and
each is written in unary as `[true, …, true]`.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, Theorem 2. -/
def WellFormed (σ k : ℕ) (i : Instance) : Prop :=
  (∀ r ∈ i.1, (∀ c ∈ r, c < σ) ∧ k ≤ r.length) ∧
    i.2.length = σ ^ (k + 1) ∧ ∀ u ∈ i.2, ∀ b ∈ u, b = true

/-- **Feasible instances.** Over the alphabet $\{0, \dots, \sigma - 1\}$ at order $k$, an instance
is feasible when some string is a solution (`IsSolution`) for its reads and multiplicities.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, Theorem 2. -/
def Feasible (σ k : ℕ) (i : Instance) : Prop :=
  ∃ S, IsSolution σ k i.1 i.mult S

end Instance

open Classical in
/-- **De Bruijn superwalk with multiplicities as a decision problem.** Over the alphabet
$\{0, \dots, \sigma - 1\}$ at order $k$, the decision problem accepts a bitstring exactly when
it decodes, under the canonical bitstring encoding of `Instance`, to a well-formed feasible
instance; it rejects every bitstring that decodes to no instance.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, Theorem 2. -/
noncomputable def dbsmDec (σ k : ℕ) : ComplexityTheory.DecisionProblem := fun x =>
  match BitstringEncoding.bitDecode (α := Instance) x with
  | some i => decide (i.WellFormed σ k ∧ i.Feasible σ k)
  | none => false

/-- **NP-hardness of de Bruijn superwalk with multiplicities** (Kapun and Tsarev, Theorem 2).
For every alphabet size $\sigma \ge 2$ and every positive order $k$, the De Bruijn Superwalk
with Multiplicities problem over the alphabet $\{0, \dots, \sigma - 1\}$ at order $k$ — given
reads and a multiplicity $m(e) \in \mathbb{Z}_{\ge 0}$ for every edge $e$, is there a walk
traversing every edge $e$ exactly $m(e)$ times and containing every read as a subwalk? — is
NP-hard (`Cslib.Complexity.NPHard`) as the decision problem `dbsmDec σ k` over the canonical
bitstring encoding of instances: every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, Theorem 2; the proof is the reduction from Common
Superstring with Multiplicities over the binary alphabet (Theorem 1 of the same paper). -/
public theorem_wanted dbsmDec_npHard (σ k : ℕ) (hσ : 2 ≤ σ) (hk : 0 < k) :
    Cslib.Complexity.NPHard (dbsmDec σ k)

end WantedExt.Biology.DeBruijnSuperwalkMultiplicitiesWanted
