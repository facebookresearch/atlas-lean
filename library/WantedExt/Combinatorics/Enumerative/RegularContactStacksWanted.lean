/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.PowerSeries.Basic
public import MathlibExt.Combinatorics.Enumerative.LinearStacks

/-!
# Regular contact stacks and down–level–up paths

For positive `m` and `d`, state the degree-preserving bijection between `m`-regular `d`-contact
stacks and the admissible paths from height zero to height zero: the `m`-regular paths divided into
down–level–up pieces of length `d` that avoid the pattern `Λ`. State also the corresponding
generating-function system.
The stack side uses `ArcDiagram`'s finite diagrams on the vertices `1, …, n`.
-/

@[expose] public section

open scoped BigOperators

namespace WantedExt.Combinatorics.Enumerative.RegularContactStacks

/-- A diagram on the vertices $1,\ldots,n$ is $d$-contact if every vertex has total degree at
most $d$. The total degree is the sum of its closing and opening degrees.

Source: Guo, Jin, Sun and Xu, *Advances in Applied Mathematics* 158 (2024), 102722, §1;
https://doi.org/10.1016/j.aam.2024.102722. -/
def IsDContact (n d : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  ∀ v ∈ Finset.Icc 1 n, ArcDiagram.ldeg D v + ArcDiagram.rdeg D v ≤ d

instance (n d : ℕ) (D : Finset (ℕ × ℕ)) : Decidable (IsDContact n d D) := by
  unfold IsDContact
  infer_instance

/-- The finite set of $m$-regular $d$-contact stacks on $1,\ldots,n$: the noncrossing diagrams
whose arcs have length at least $m$ and whose vertices have degree at most $d$.

Source: Guo, Jin, Sun and Xu, §1 and §2, the set $S_{m,d}(n)$. -/
def regularContactStacks (m d n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (ArcDiagram.diagrams n).filter fun D =>
    ArcDiagram.IsStack n D ∧ ArcDiagram.IsMRegular m D ∧ IsDContact n d D

/-- The three unit steps $D,L,U$ of a down–level–up path, with vertical displacements
$-1,0,1$ respectively.

Source: Guo, Jin, Sun and Xu, §2, definition of a DLU path. -/
inductive Step where
  | down
  | level
  | up
  deriving DecidableEq

/-- The vertical displacement of one step is $-1$ for $D$, $0$ for $L$, and $1$ for $U$.

Source: Guo, Jin, Sun and Xu, §2, definition of a DLU path. -/
def Step.rise : Step → ℤ
  | .down => -1
  | .level => 0
  | .up => 1

/-- The net vertical displacement of a step word is the sum of its step displacements.

Source: derived here from the DLU step convention in Guo, Jin, Sun and Xu, §2. -/
def rise (w : List Step) : ℤ := (w.map Step.rise).sum

/-- A balanced word has net displacement zero and nonnegative displacement at every prefix.
It describes a path beginning and ending at the same height and never below that height.

Source: Guo, Jin, Sun and Xu, §2, the condition imposed on the middle word of $\Lambda$. -/
def Balanced (w : List Step) : Prop :=
  rise w = 0 ∧ ∀ i ≤ w.length, 0 ≤ rise (w.take i)

/-- A piece of length $d$ records a pair $(a,c)$ of nonnegative down and up counts with
$a+c\le d$; the level count is $d-a-c$.

Source: Guo, Jin, Sun and Xu, §2, definition of a piece $D^aL^bU^c$. -/
abbrev Piece (d : ℕ) := {ac : Fin (d + 1) × Fin (d + 1) // ac.1.val + ac.2.val ≤ d}

/-- The word of a piece with down count $a$ and up count $c$ is $D^a L^{d-a-c} U^c$.

Source: Guo, Jin, Sun and Xu, §2, definition of a piece. -/
def Piece.steps {d : ℕ} (p : Piece d) : List Step :=
  List.replicate p.val.1.val .down ++
    List.replicate (d - p.val.1.val - p.val.2.val) .level ++
    List.replicate p.val.2.val .up

/-- A path word concatenates its $n$ pieces in vertex order, giving $dn$ steps.

Source: Guo, Jin, Sun and Xu, §2, definition of a DLU path. -/
def word {n d : ℕ} (p : Fin n → Piece d) : List Step :=
  (List.ofFn p).flatMap Piece.steps

/-- A word has a short excursion if it contains $UL^{dj}D$ for some integer $j\ge0$ with
$j+2\le m$. Thus for $m=1$ there is no forbidden excursion of this type.

Source: Guo, Jin, Sun and Xu, §2, regularity of a DLU path. -/
def HasShortExcursion (m d : ℕ) (w : List Step) : Prop :=
  ∃ pre post : List Step, ∃ j : ℕ, j + 2 ≤ m ∧
    w = pre ++ [.up] ++ List.replicate (d * j) .level ++ [.down] ++ post

/-- The forbidden pattern $\Lambda$ is a subword $UUPDD$ with a balanced middle word $P$,
where each doubled step lies wholly inside a piece. The remainders locate the two starting
positions within their respective pieces.

Source: Guo, Jin, Sun and Xu, §2, the pattern $\Lambda$. -/
def HasLambda (d : ℕ) (w : List Step) : Prop :=
  ∃ pre mid post : List Step,
    w = pre ++ [.up, .up] ++ mid ++ [.down, .down] ++ post ∧
    pre.length % d + 1 < d ∧ (pre.length + 2 + mid.length) % d + 1 < d ∧
    Balanced mid

/-- To test a path $M$ with endpoint heights $s,t\le d$, form the padded word
$L^{d-s}U^s M D^t L^{d-t}$. It must be balanced and contain neither a short excursion
$UL^{dj}D$ with $j+2\le m$ nor a $\Lambda$ pattern.

Source: Guo, Jin, Sun and Xu, §3, the endpoint-padding rule on p. 8 of arXiv:2305.14170. -/
def IsAdmissible {n : ℕ} (m d s t : ℕ) (p : Fin n → Piece d) : Prop :=
  s ≤ d ∧ t ≤ d ∧
  let w := List.replicate (d - s) Step.level ++ List.replicate s Step.up ++ word p ++
    List.replicate t Step.down ++ List.replicate (d - t) Step.level
  Balanced w ∧ ¬ HasShortExcursion m d w ∧ ¬ HasLambda d w

/-- Piece $i$ uses the closing degree of vertex $i+1$ for its down count and the opening degree
for its up count. The shift by one matches the diagram's vertex numbering $1,\ldots,n$.

Source: Guo, Jin, Sun and Xu, §2, the vertexwise map in Lemma 1. -/
def Encodes {n d : ℕ} (D : Finset (ℕ × ℕ)) (p : Fin n → Piece d) : Prop :=
  ∀ i, (p i).val.1.val = ArcDiagram.ldeg D (i.val + 1) ∧
    (p i).val.2.val = ArcDiagram.rdeg D (i.val + 1)

/-- For $m,d\ge1$, the $m$-regular $d$-contact stacks on $n$ vertices correspond bijectively
to the $m$-regular $\Lambda$-avoiding DLU paths with $n$ pieces, from height zero to height zero.
The bijection sends each stack to the piece word determined by its closing and opening degrees.

Source: Guo, Jin, Sun and Xu, §2, Lemma 1, https://doi.org/10.1016/j.aam.2024.102722. -/
public theorem_wanted contactStackEquiv (m d n : ℕ) (hm : 0 < m) (hd : 0 < d) :
    ∃ e : {D // D ∈ regularContactStacks m d n} ≃
        {p : Fin n → Piece d // IsAdmissible m d 0 0 p},
      ∀ D, Encodes D.val (e D).val

/-- Let $S_{m,d}(X)$ count $m$-regular $d$-contact stacks by number of vertices.
For $d\ge1$, the coefficient of $X^{dn}$ in $S_{m,d}(X^d)$ is the cardinality of
`regularContactStacks m d n`. Indices not divisible by $d$ have coefficient zero.

Source: Guo, Jin, Sun and Xu, §2, the definition of $S_{m,d}$ on p. 7 of arXiv:2305.14170,
and Theorem 1, equation (1.1), for the substitution $X\mapsto X^d$. -/
noncomputable def stackSeriesDilated (m d : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun k => if d ∣ k then ((regularContactStacks m d (k / d)).card : ℤ) else 0

/-- For $d\ge1$, $G^{\langle s,t\rangle}_{m,d}$ counts admissible paths from $s$ to $t$ by
weight $X^{dn}$ for $n$ pieces. The two padding pieces test admissibility and do not contribute
to the exponent.

Source: Guo, Jin, Sun and Xu, §1 and §3, the series $G$ of Theorem 1. -/
noncomputable def pathSeries (m d s t : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun k =>
    if d ∣ k then ({p : Fin (k / d) → Piece d | IsAdmissible m d s t p}.ncard : ℤ) else 0

/-- The short-excursion polynomial $C_{m,d}=\sum_{j=0}^{m-2}X^{dj}$, interpreted as an empty
sum for $m=0$ and $m=1$. For positive $m$ and $d$ this is the finite-sum form of
$(X^{d(m-1)}-1)/(X^d-1)$.

Source: Guo, Jin, Sun and Xu, Theorem 1, definition of $C_{m,d}$. -/
noncomputable def shortSeries (m d : ℕ) : PowerSeries ℤ :=
  ∑ j ∈ Finset.range (m - 1), PowerSeries.X ^ (d * j)

/-- The signed term $A_{s,t}$ in the first-return equations is
$$(-1)^t \delta_{s,t} C_{m,d}+\sum_{i=0}^{t-1}(-1)^{t-i+1}G_{s-t+i,i}.$$
It is used with $s\ge t$; in the definition, $s-t$ is subtraction truncated at zero.

Source: Guo, Jin, Sun and Xu, §3, equation (3.3). -/
noncomputable def firstReturnTerm (m d s t : ℕ) : PowerSeries ℤ :=
  (if s = t then (-1) ^ t * shortSeries m d else 0) +
    ∑ i ∈ Finset.range t, (-1) ^ (t - i + 1) * pathSeries m d (s - t + i) i

/-- For $m,d\ge1$, the dilated stack series equals $G_{0,0}$. The generating functions satisfy
$$G_{0,0}=1+X^d\sum_{i=0}^d G_{i,0}$$
and, for $0\le t\le s\le d$ other than $(s,t)=(0,0)$,
$$G_{s,t}=A_{s,t}+X^d\sum_{a=1}^d A_{\max(s,a),\min(s,a)}\sum_{c=0}^{d-a}G_{c,t},$$
where $A_{s,t}$ is `firstReturnTerm`. Also $G_{s,t}=G_{t,s}$ for $s,t\le d$.

Source: Guo, Jin, Sun and Xu, Theorem 1, equations (1.1)–(1.2), with the diagonal cases
from §3, equations (3.2)–(3.4), and symmetry from §3, Lemma 2 (arXiv:2305.14170, p. 9);
https://doi.org/10.1016/j.aam.2024.102722. -/
public theorem_wanted regularContactStackSeries (m d : ℕ) (hm : 0 < m) (hd : 0 < d) :
    let G := pathSeries m d
    stackSeriesDilated m d = G 0 0 ∧
      G 0 0 = 1 + PowerSeries.X ^ d * ∑ i ∈ Finset.range (d + 1), G i 0 ∧
      (∀ s t : ℕ, t ≤ s → s ≤ d → (s, t) ≠ (0, 0) →
        G s t = firstReturnTerm m d s t + PowerSeries.X ^ d *
          ∑ a ∈ Finset.Icc 1 d, firstReturnTerm m d (max s a) (min s a) *
            (∑ c ∈ Finset.range (d - a + 1), G c t)) ∧
      ∀ s t : ℕ, s ≤ d → t ≤ d → G s t = G t s

/-- For $m\ge1$, write $A=\sum_{j=0}^m X^j-2X$. The series of $m$-regular one-contact stacks
satisfies
$$2X^2 S_{m,1}(X) = A - \sqrt{A^2-4X^2},$$
with the square root chosen to have constant coefficient $1$. This is the radical formula
without division by $X^2$ in the power-series ring.

Source: Guo, Jin, Sun and Xu, §4, the simple-stack formula on p. 12 of arXiv:2305.14170;
https://doi.org/10.1016/j.aam.2024.102722. -/
public theorem_wanted simpleStackSeries (m : ℕ) (hm : 0 < m) :
    let A : PowerSeries ℤ := (∑ j ∈ Finset.range (m + 1), PowerSeries.X ^ j) - 2 * PowerSeries.X
    ∃ r : PowerSeries ℤ, PowerSeries.constantCoeff r = 1 ∧ r ^ 2 = A ^ 2 - 4 * PowerSeries.X ^ 2 ∧
      2 * PowerSeries.X ^ 2 * stackSeriesDilated m 1 = A - r

end WantedExt.Combinatorics.Enumerative.RegularContactStacks
