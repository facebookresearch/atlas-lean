/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.GraphColoringDefs
public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesDefs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# Sparse certificates for PARTITION INTO CLIQUES

The vertex count of a PARTITION INTO CLIQUES instance is written in binary, so a certificate
cannot list the vertices. This file gives a polynomial-time verifier whose certificate lists
`n - K` pairs `(v, r)` redirecting vertices to representatives of their blocks, together with
tools for checks over all pairs or triples of input edges, and proves NP membership for every
restriction of PARTITION INTO CLIQUES to a graph class that such a check decides.

## Main results

* `mem_NP_of_edgeCheck`: a restriction of PARTITION INTO CLIQUES to the graphs with a property
  that a polynomial-time check of the edge list decides belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesSparseCertificate

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open PartitionIntoCliques (PartitionIntoCliquesInstance PartitionIntoCliquesFeasible)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumWeightConnectedSubgraph (polyNatAdd size_decodeNat_le)

/-- **Edges in either orientation.** For a finite list $E$ of pairs of natural numbers and natural
numbers $a$ and $b$, $E$ joins $a$ and $b$ when $(a, b)$ or $(b, a)$ is an entry of $E$. The empty
list joins no pair.

This relation is introduced here. -/
public def Joined (E : List (ℕ × ℕ)) (a b : ℕ) : Prop := (a, b) ∈ E ∨ (b, a) ∈ E

/-- **Edges in either orientation, unfolded.** For a finite list $E$ of pairs of natural numbers
and natural numbers $a$ and $b$, $E$ joins $a$ and $b$ if and only if $(a, b)$ or $(b, a)$ is an
entry of $E$.

Source: derived here. -/
public theorem joined_def {E : List (ℕ × ℕ)} {a b : ℕ} : Joined E a b ↔ (a, b) ∈ E ∨ (b, a) ∈ E :=
  Iff.rfl

-- A redirection `e` is an edge from its vertex to a representative that is not itself redirected;
-- each vertex has one representative, and vertices with the same representative are joined.
private def Compatible (E : List (ℕ × ℕ)) (e f : ℕ × ℕ) : Prop :=
  Joined E e.1 e.2 ∧ e.1 ≠ f.2 ∧ (e.1 = f.1 → e.2 = f.2) ∧
    (e.2 = f.2 → e.1 = f.1 ∨ Joined E e.1 f.1)

variable {n K : ℕ} {E R : List (ℕ × ℕ)}

-- The identity coloring needs no certificate beyond the edge list itself.
private theorem identity_ok (h : GraphColoring.WellFormed (n, E, n)) :
    GraphColoring.Verification.ok n n E E = true := by
  open GraphColoring.Verification in
    have hr : recs E E = E.map (fun e => (e.1, e.2, e.1, e.2)) := by
      simpa using recs_map E id
    simp only [ok, hr, Bool.and_eq_true, beq_self_eq_true, true_and, Bool.or_eq_true,
      beq_iff_eq, bne_iff_ne, List.all_map, List.all_eq_true, Function.comp_apply,
      single_iff, allPairs_iff, List.pairwise_map]
    refine ⟨⟨eq_or_ne n 0, fun e he => ?_⟩, h.1.imp_of_mem fun {e f} he hf hne => ?_⟩
    · obtain ⟨ha, hb, hab, -⟩ := h.2 e he
      exact ⟨ha, hb, ha, hb, hab, hab⟩
    · rw [pairOk_iff]
      exact ⟨fun heq => hne (Prod.ext heq.1 heq.2),
        fun heq => (h.2 f hf).2.2.2 ((Prod.ext heq.1 heq.2 : e = (f.2, f.1)) ▸ he),
        id, id, id, id⟩

-- The vertices not redirected by `R` index all blocks, including the isolated vertices.
private theorem feasible_of_links (hw : GraphColoring.WellFormed (n, R, n))
    (hlen : K + R.length = n) (hp : ∀ e ∈ R, ∀ f ∈ R, Compatible E e f) :
    PartitionIntoCliquesFeasible (n, E, K) := by
  let D := (R.map Prod.fst).toFinset
  let S := Finset.range n \ D
  have hD : D ⊆ Finset.range n := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact Finset.mem_range.mpr (hw.2 _ he).1
  have hd : (R.map Prod.fst).Nodup := hw.1.map_on fun e he f hf h =>
    Prod.ext h ((hp e he f hf).2.2.1 h)
  have hs : Fintype.card S = K := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset hD, Finset.card_range,
      List.toFinset_card_of_nodup hd, List.length_map]
    omega
  have cover (u : Fin n) : ∃ r : S, u.val = r.val ∨ (u.val, r.val) ∈ R := by
    by_cases hu : u.val ∈ D
    · obtain ⟨⟨a, b⟩, hab, ha⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
      have hb : b ∉ D := by
        intro h
        obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
        exact (hp _ he _ hab).2.1 heq
      exact ⟨⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hw.2 _ hab).2.1, hb⟩⟩,
        Or.inr ((show a = u.val from ha) ▸ hab)⟩
    · exact ⟨⟨u.val, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr u.isLt, hu⟩⟩, Or.inl rfl⟩
  choose r hr using cover
  let num := Fintype.equivFin S
  refine ⟨_, hs.le, fun u => num (r u), fun j u hu v hv hne => ⟨hne, ?_⟩⟩
  have he : r u = r v := num.injective ((show num (r u) = j from hu).trans hv.symm)
  have hu' := hr u
  rw [he] at hu'
  change Joined E u v
  rcases hu' with hu' | hu' <;> rcases hr v with hv' | hv'
  · exact (hne (Fin.ext (hu'.trans hv'.symm))).elim
  · rw [hu']
    exact (hp _ hv' _ hv').1.symm
  · rw [hv']
    exact (hp _ hu' _ hu').1
  · exact ((hp _ hu' _ hv').2.2.2 rfl).resolve_left (fun h => hne (Fin.ext h))

-- Conversely, keep one representative per block and redirect `n - K` other vertices to theirs;
-- extra representatives stay as singleton blocks.
private theorem links_of_feasible (hK : 0 < K ∧ K ≤ n)
    (hf : PartitionIntoCliquesFeasible (n, E, K)) :
    ∃ R : List (ℕ × ℕ), GraphColoring.WellFormed (n, R, n) ∧ K + R.length = n ∧
      ∀ e ∈ R, ∀ f ∈ R, Compatible E e f := by
  obtain ⟨k, hk, c, hc⟩ := hf
  have : Nonempty (Fin n) := ⟨⟨0, hK.1.trans_le hK.2⟩⟩
  let r : Fin k → Fin n := Function.invFun c
  let S := Finset.univ.image r
  have hs : S.card ≤ K := Finset.card_image_le.trans (by simpa using hk)
  obtain ⟨D, hD, hd⟩ := Finset.le_card_iff_exists_subset_card.mp
    (show n - K ≤ Sᶜ.card by rw [Finset.card_compl, Fintype.card_fin]; omega)
  let link (u : Fin n) : ℕ × ℕ := (u.val, (r (c u)).val)
  have sep (u : Fin n) (hu : u ∈ D) (j : Fin k) : u.val ≠ (r j).val := by
    intro he
    exact Finset.mem_compl.mp (hD hu) ((Fin.ext he : u = r j).symm ▸
      Finset.mem_image_of_mem r (Finset.mem_univ j))
  have same (u : Fin n) : c (r (c u)) = c u := Function.invFun_eq ⟨u, rfl⟩
  have edge (u v : Fin n) (he : c u = c v) (hne : u ≠ v) : Joined E u v :=
    (hc (c v) he rfl hne).2
  refine ⟨D.toList.map link, ⟨D.nodup_toList.map (fun _ _ h => Fin.ext (congrArg Prod.fst h)),
    ?_⟩, ?_, ?_⟩
  · intro e he
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
    refine ⟨u.isLt, (r (c u)).isLt, sep u (Finset.mem_toList.mp hu) _, ?_⟩
    intro h
    obtain ⟨v, hv, heq⟩ := List.mem_map.mp h
    exact sep v (Finset.mem_toList.mp hv) (c u) (congrArg Prod.fst heq)
  · rw [List.length_map, Finset.length_toList, hd, Nat.add_sub_of_le hK.2]
  · intro e he f hf
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hf
    have h := sep u (Finset.mem_toList.mp hu)
    refine ⟨edge u _ (same u).symm (fun he => h _ (congrArg Fin.val he)), h (c v),
      fun he => congrArg (fun w => (r (c w)).val) (Fin.ext he : u = v), fun he => ?_⟩
    by_cases huv : u = v
    · exact Or.inl (congrArg Fin.val huv)
    · exact Or.inr (edge u v ((same u).symm.trans
        ((congrArg c (Fin.ext he : r (c u) = r (c v))).trans (same v))) huv)

/-! ### Checks on the input tapes -/

private def simple (N L : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit L ++ N)) L

private theorem simple_iff {N L : List Bool} (hn : bitDecode N = some n)
    (he : bitDecode L = some E) : simple N L = true ↔ GraphColoring.WellFormed (n, E, n) := by
  have h : bitDecode (α := GraphColoring.GraphColoringInstance) (delimit N ++ (delimit L ++ N)) =
      some (n, E, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, Option.map_some]
  rw [simple, GraphColoring.Verification.gcCheck, h, he]
  exact ⟨fun ok => (GraphColoring.Verification.sound ok).1, identity_ok⟩

-- Search for either orientation, comparing decoded numbers, not their possibly noncanonical codes.
private def matchesEdge (p q : List Bool) : Bool :=
  (decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))) ||
  (decide (decodeNat (firstFrame p) = decodeNat (afterFrame q)) &&
    decide (decodeNat (afterFrame p) = decodeNat (firstFrame q)))

/-- **Edge lookup on bit strings.** Write
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. For a bit string $s$, let
$\mathrm{first}(s)$ be the payload of the first self-delimiting frame of $s$ and $\mathrm{after}(s)$
the bit string after that frame: $\mathrm{first}(\delta(p) r) = p$ and
$\mathrm{after}(\delta(p) r) = r$ for all bit strings $p$ and $r$, and when $s$ has no complete
first frame, that is, when $s$ is $(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k)$ or
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k, \mathrm{true})$ for some $k \ge 0$ and bits
$q_1, \dots, q_k$, $\mathrm{first}(s) = (q_1, \dots, q_k)$ and $\mathrm{after}(s)$ is empty. Write
$\mathrm{val}(p)$ for the natural number that the binary decoding of natural numbers assigns to a
bit string $p$, canonical or not: reading $\mathrm{true}$ as $1$ and $\mathrm{false}$ as $0$, the
empty bit string has value $0$, and $p = (p_0, \dots, p_m)$ has value $\sum_{i < m} p_i 2^i + 2^m$
if $p_m = 1$ and $\sum_{i < m} p_i 2^i + 2^{m+1}$ if $p_m = 0$. For bit strings $L$, $a$ and $b$,
$\mathrm{joined}(L, a, b)$ is true exactly when $L = \delta(L_1) \cdots \delta(L_m)$ for some
$m \ge 0$ and bit strings $L_1, \dots, L_m$ such that, for some $i$,
$(\mathrm{val}(\mathrm{first}(L_i)), \mathrm{val}(\mathrm{after}(L_i)))$ is
$(\mathrm{val}(a), \mathrm{val}(b))$ or $(\mathrm{val}(b), \mathrm{val}(a))$; otherwise it is false.
In particular, it is false when $L$ is empty or is not a concatenation of self-delimiting forms. On
a bit string $L$ that decodes to a list $E$ of pairs of natural numbers, it decides whether $E$
joins $\mathrm{val}(a)$ and $\mathrm{val}(b)$.

This lookup is introduced here. -/
public def joined (L a b : List Bool) : Bool := anyF matchesEdge (delimit a ++ b) L

/-- **Characterization of the edge lookup.** Write $\mathrm{val}(p)$ for the natural number that the
binary decoding of natural numbers assigns to a bit string $p$, canonical or not: reading
$\mathrm{true}$ as $1$ and $\mathrm{false}$ as $0$, the empty bit string has value $0$, and
$p = (p_0, \dots, p_m)$ has value $\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and
$\sum_{i < m} p_i 2^i + 2^{m+1}$ if $p_m = 0$. Let $E$ be a finite list of pairs of natural numbers
and $L$ a bit string that decodes to $E$. Then for all bit strings $a$ and $b$,
$\mathrm{joined}(L, a, b)$ is true if and only if $(\mathrm{val}(a), \mathrm{val}(b))$ or
$(\mathrm{val}(b), \mathrm{val}(a))$ is an entry of $E$.

Source: derived here. -/
public theorem joined_iff {L : List Bool} (he : bitDecode L = some E) (a b : List Bool) :
    joined L a b = true ↔ Joined E (decodeNat a) (decodeNat b) := by
  have h : joined L a b = E.any (fun e => decide ((decodeNat a, decodeNat b) = e ∨
      (decodeNat b, decodeNat a) = e)) := by
    refine anyF_decode he ?_
    rintro q ⟨u, v⟩ hq
    obtain ⟨hu, hv⟩ := decode_pair_fields hq
    rw [Bool.eq_iff_iff]
    simp only [matchesEdge, firstFrame_delimit, afterFrame_delimit, Option.some.inj hu,
      Option.some.inj hv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
    tauto
  rw [h, List.any_eq_true, Joined]
  simp [and_or_left, exists_or]

/-- **All pairs of entries.** Write
$\delta(u) = (\mathrm{true}, u_1, \dots, \mathrm{true}, u_n, \mathrm{false})$ for the
self-delimiting form of a bit string $u = (u_1, \dots, u_n)$. Let $p$ map triples of bit strings to
Booleans and let $G$ and $L$ be bit strings. Then $\mathrm{pairs}_p(G, L)$ is true exactly when
$L = \delta(L_1) \cdots \delta(L_m)$ for some $m \ge 0$ and bit strings $L_1, \dots, L_m$ with
$p(G, L_i, L_j)$ true for all $i$ and $j$ with $1 \le i, j \le m$; otherwise it is false. In
particular, it is true when $L$ is empty and false when $L$ is not a concatenation of
self-delimiting forms. On a bit string that decodes to a list $R$, it checks a property of all
ordered pairs of entries of $R$, with $G$ as a common parameter.

This check is introduced here. -/
public def pairs (p : List Bool → List Bool → List Bool → Bool) (G L : List Bool) : Bool :=
  allF (fun c a => allF (fun d b => p (firstFrame d) (afterFrame d) b)
    (delimit (firstFrame c) ++ a) (afterFrame c)) (delimit G ++ L) L

/-- **Characterization of the pair check.** Let $R$ be a finite list of pairs of natural numbers,
$L$ a bit string that decodes to $R$, $G$ a bit string, $p$ a map from triples of bit strings to
Booleans and $P$ a relation on pairs of natural numbers such that $p(G, a, b)$ is true exactly when
$P(e, f)$ holds, for all bit strings $a$ and $b$ that decode to pairs $e$ and $f$. Then
$\mathrm{pairs}_p(G, L)$ is true if and only if $P(e, f)$ holds for all entries $e$ and $f$ of $R$.

Source: derived here. -/
public theorem pairs_iff {p : List Bool → List Bool → List Bool → Bool} {G L : List Bool}
    (hL : bitDecode L = some R) (P : ℕ × ℕ → ℕ × ℕ → Prop)
    (hp : ∀ a b e f, bitDecode a = some e → bitDecode b = some f → (p G a b = true ↔ P e f)) :
    pairs p G L = true ↔ ∀ e ∈ R, ∀ f ∈ R, P e f := by
  classical
  have h : pairs p G L = R.all fun e => R.all fun f => decide (P e f) := by
    refine allF_decode hL fun a e ha => ?_
    simp only [firstFrame_delimit, afterFrame_delimit]
    refine allF_decode hL fun b f hb => ?_
    rw [firstFrame_delimit, afterFrame_delimit, Bool.eq_iff_iff, decide_eq_true_eq,
      hp a b e f ha hb]
  simp only [h, List.all_eq_true, decide_eq_true_eq]

/-- **All triples of entries.** Write
$\delta(u) = (\mathrm{true}, u_1, \dots, \mathrm{true}, u_n, \mathrm{false})$ for the
self-delimiting form of a bit string $u = (u_1, \dots, u_n)$. Let $p$ map quadruples of bit strings
to Booleans and let $G$ and $L$ be bit strings. Then $\mathrm{triples}_p(G, L)$ is true exactly when
$L = \delta(L_1) \cdots \delta(L_m)$ for some $m \ge 0$ and bit strings $L_1, \dots, L_m$ with
$p(G, L_i, L_j, L_k)$ true for all $i$, $j$ and $k$ with $1 \le i, j, k \le m$; otherwise it is
false. In particular, it is true when $L$ is empty and false when $L$ is not a concatenation of
self-delimiting forms. On a bit string that decodes to a list $R$, it checks a property of all
ordered triples of entries of $R$, with $G$ as a common parameter.

This check is introduced here. -/
public def triples (p : List Bool → List Bool → List Bool → List Bool → Bool) (G L : List Bool) :
    Bool :=
  allF (fun c a => allF (fun d b => allF
      (fun t g => p (firstFrame t) (firstFrame (afterFrame t)) (afterFrame (afterFrame t)) g)
      (delimit (firstFrame d) ++ (delimit (firstFrame (afterFrame d)) ++ b))
      (afterFrame (afterFrame d)))
    (delimit (firstFrame c) ++ (delimit a ++ afterFrame c)) (afterFrame c))
  (delimit G ++ L) L

/-- **Characterization of the triple check.** Let $R$ be a finite list of pairs of natural numbers,
$L$ a bit string that decodes to $R$, $G$ a bit string, $p$ a map from quadruples of bit strings to
Booleans and $P$ a ternary relation on pairs of natural numbers such that $p(G, a, b, d)$ is true
exactly when $P(e, f, g)$ holds, for all bit strings $a$, $b$ and $d$ that decode to pairs $e$,
$f$ and $g$. Then $\mathrm{triples}_p(G, L)$ is true if and only if $P(e, f, g)$ holds for all
entries $e$, $f$ and $g$ of $R$.

Source: derived here. -/
public theorem triples_iff {p : List Bool → List Bool → List Bool → List Bool → Bool}
    {G L : List Bool} (hL : bitDecode L = some R) (P : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → Prop)
    (hp : ∀ a b d e f g, bitDecode a = some e → bitDecode b = some f → bitDecode d = some g →
      (p G a b d = true ↔ P e f g)) :
    triples p G L = true ↔ ∀ e ∈ R, ∀ f ∈ R, ∀ g ∈ R, P e f g := by
  classical
  have h : triples p G L = R.all fun e => R.all fun f => R.all fun g => decide (P e f g) := by
    refine allF_decode hL fun a e ha => ?_
    simp only [firstFrame_delimit, afterFrame_delimit]
    refine allF_decode hL fun b f hb => ?_
    simp only [firstFrame_delimit, afterFrame_delimit]
    refine allF_decode hL fun d g hd => ?_
    simp only [firstFrame_delimit, afterFrame_delimit]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, hp a b d e f g ha hb hd]
  simp only [h, List.all_eq_true, decide_eq_true_eq]

private def compatible (G a b : List Bool) : Bool :=
  joined G (firstFrame a) (afterFrame a) &&
    !decide (decodeNat (firstFrame a) = decodeNat (afterFrame b)) &&
    (!decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) ||
      decide (decodeNat (afterFrame a) = decodeNat (afterFrame b))) &&
    (!decide (decodeNat (afterFrame a) = decodeNat (afterFrame b)) ||
      decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) ||
      joined G (firstFrame a) (firstFrame b))

-- On decoded redirections, the test on bit strings is the compatibility condition.
private theorem compatible_decode {G a b : List Bool} {u v r s : ℕ} (he : bitDecode G = some E)
    (ha : bitDecode a = some (u, v)) (hb : bitDecode b = some (r, s)) :
    compatible G a b = true ↔ Compatible E (u, v) (r, s) := by
  rw [← Option.some.inj (decode_pair_fields ha).1, ← Option.some.inj (decode_pair_fields ha).2,
    ← Option.some.inj (decode_pair_fields hb).1, ← Option.some.inj (decode_pair_fields hb).2]
  simp only [compatible, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    decide_eq_true_eq, joined_iff he, Compatible, ne_eq, imp_iff_not_or, and_assoc, or_assoc]

private theorem links_check {G L : List Bool} (he : bitDecode G = some E)
    (hl : bitDecode L = some R) :
    pairs compatible G L = true ↔ ∀ e ∈ R, ∀ f ∈ R, Compatible E e f :=
  pairs_iff hl _ fun _ _ _ _ ha hb => compatible_decode he ha hb

-- The witness contains the number of redirections and the list itself. The first field lets
-- the verifier check the binary sum without constructing a binary numeral from a frame count.
private def check (ok : List Bool → Bool) (N G B D L : List Bool) : Bool :=
  simple N G && !decide (decodeNat B = 0) && ok G && simple N L &&
    decide (decodeNat B + decodeNat D = decodeNat N) && frameCountEq D L && pairs compatible G L

/-- **The sparse-certificate verifier.** Write
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. Let $\mathrm{ok}$ map bit strings to
Booleans. On a pair $(x, w)$ of bit strings, $\mathrm{verifyWith}_{\mathrm{ok}}(x, w)$ is true when
$x$ decodes to a PARTITION INTO CLIQUES instance $(n, E, K)$ (vertex count $n$, edge list $E$, bound
$K$), so that $x = \delta(N) \delta(G) B$ for bit strings $N$, $G$ and $B$ that decode to $n$, $E$
and $K$, and $w$ decodes to a pair $(d, R)$ of a natural number and a list of pairs of natural
numbers such that: $E$ is a simple edge list on the vertices $0, \dots, n - 1$ (no duplicates in
either orientation, no loops, endpoints below $n$); $K \ge 1$; $\mathrm{ok}(G)$ is true; $R$ is a
simple edge list on the same vertices; $K + d = n$ and $R$ has $d$ entries; and for all entries
$(u, r)$ and $(u', r')$ of $R$, $E$ joins $u$ and $r$, $u \ne r'$, $u = u'$ implies $r = r'$, and
$r = r'$ implies $u = u'$ or that $E$ joins $u$ and $u'$. Each entry $(u, r)$ redirects the vertex
$u$ to the representative $r$ of its block. The verifier rejects every pair in which $x$ or $w$ does
not decode in this way.

This verifier is introduced here. -/
public def verifyWith (ok : List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := PartitionIntoCliquesInstance) q.1).isSome &&
    (bitDecode (α := ℕ × List (ℕ × ℕ)) q.2).isSome &&
    check ok (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (afterFrame q.2)

private theorem verify_iff {ok : List Bool → Bool} {P : PartitionIntoCliquesInstance → Prop}
    (hok : ∀ {n K : ℕ} {E : List (ℕ × ℕ)} {G : List Bool}, bitDecode G = some E →
      GraphColoring.WellFormed (n, E, n) → (ok G = true ↔ P (n, E, K)))
    {x w : List Bool} {d : ℕ} (hx : bitDecode x = some (n, E, K))
    (hw : bitDecode w = some (d, R)) : verifyWith ok (x, w) = true ↔
      (PartitionIntoCliques.WellFormed (n, E, K) ∧ P (n, E, K)) ∧
        GraphColoring.WellFormed (n, R, n) ∧ K + R.length = n ∧ R.length = d ∧
          ∀ e ∈ R, ∀ f ∈ R, Compatible E e f := by
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hrest
  obtain ⟨hd, hl⟩ := decode_pair_fields hw
  simp only [verifyWith, hx, hw, Option.isSome_some, check, Bool.and_eq_true, true_and,
    simple_iff hn he, simple_iff hn hl, links_check he hl, frameCountEq_decode hl,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Option.some.inj hn,
    Option.some.inj hk, Option.some.inj hd]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hg, hK⟩, hc⟩, hr⟩, heq⟩, rfl⟩, hp⟩
    exact ⟨⟨⟨hg, Nat.pos_of_ne_zero hK, Nat.le.intro heq⟩, (hok he hg).mp hc⟩, hr, heq, rfl, hp⟩
  · rintro ⟨⟨⟨hg, hK, -⟩, hc⟩, hr, heq, rfl, hp⟩
    exact ⟨⟨⟨⟨⟨⟨hg, hK.ne'⟩, (hok (n := n) (K := K) he hg).mpr hc⟩, hr⟩, heq⟩, rfl⟩, hp⟩

/-! ### Polynomial running time -/

private theorem polySimple {N L : List Bool → List Bool} (hn : IsPolyTime N)
    (hl : IsPolyTime L) : IsPolyTime fun s => simple (N s) (L s) :=
  (polyPair (polyPack hn (polyPack hl hn)) hl).comp GraphColoring.Verification.isPolyTime_gcCheck

/-- **The edge lookup runs in polynomial time.** If $G$, $a$ and $b$ are polynomial-time maps on
bit strings, then so is $s \mapsto \mathrm{joined}(G(s), a(s), b(s))$.

Source: derived here. -/
public theorem polyJoined {G a b : List Bool → List Bool} (hg : IsPolyTime G) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => joined (G s) (a s) (b s) := by
  have h₁ := polyFirstFrame.comp polyFirstFrame
  have h₂ := polyFirstFrame.comp polyAfterFrame
  have h₃ := polyAfterFrame.comp polyFirstFrame
  have h₄ := polyAfterFrame.comp polyAfterFrame
  have hm : IsPolyTime fun s => matchesEdge (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.and (polyNatEq h₁ h₃) (polyNatEq h₂ h₄))
      (combine Bool.and (polyNatEq h₁ h₄) (polyNatEq h₂ h₃))
  exact polyAnyF hm (polyPack ha hb) hg

/-- **The pair check runs in polynomial time.** Write
$\delta(u) = (\mathrm{true}, u_1, \dots, \mathrm{true}, u_n, \mathrm{false})$ for the
self-delimiting form of a bit string $u = (u_1, \dots, u_n)$. For a bit string $s$, let
$\mathrm{first}(s)$ be the payload of the first self-delimiting frame of $s$ and $\mathrm{after}(s)$
the bit string after that frame: $\mathrm{first}(\delta(u) r) = u$ and
$\mathrm{after}(\delta(u) r) = r$ for all bit strings $u$ and $r$, and when $s$ has no complete
first frame, that is, when $s$ is $(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k)$ or
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k, \mathrm{true})$ for some $k \ge 0$ and bits
$q_1, \dots, q_k$, $\mathrm{first}(s) = (q_1, \dots, q_k)$ and $\mathrm{after}(s)$ is empty. Let $p$
map triples of bit strings to Booleans such that the map $s \mapsto p(c_s, a_s, b_s)$ is
polynomial-time computable, where $c_s = \mathrm{first}(\mathrm{first}(s))$,
$a_s = \mathrm{after}(\mathrm{first}(s))$ and $b_s = \mathrm{after}(s)$; on
$s = \delta(\delta(c) a) b$ it takes the value $p(c, a, b)$. Let $\mathrm{pairs}_p(c, x)$ be true
exactly when $x = \delta(x_1) \cdots \delta(x_m)$ for some $m \ge 0$ and bit strings
$x_1, \dots, x_m$ with $p(c, x_i, x_j)$ true for $1 \le i, j \le m$, and false otherwise. If $G$ and
$L$ are polynomial-time computable maps from bit strings to bit strings, then the map
$s \mapsto \mathrm{pairs}_p(G(s), L(s))$ is polynomial-time computable. Polynomial-time
computability refers to the canonical bitstring encodings of bit strings and Booleans.

Source: derived here. -/
public theorem polyPairs {p : List Bool → List Bool → List Bool → Bool}
    (hp : IsPolyTime fun s => p (firstFrame (firstFrame s)) (afterFrame (firstFrame s))
      (afterFrame s)) {G L : List Bool → List Bool} (hg : IsPolyTime G) (hl : IsPolyTime L) :
    IsPolyTime fun s => pairs p (G s) (L s) := by
  have hrow : IsPolyTime fun s => allF (fun d b => p (firstFrame d) (afterFrame d) b)
      (delimit (firstFrame (firstFrame s)) ++ afterFrame s) (afterFrame (firstFrame s)) :=
    polyAllF (P := fun d b => p (firstFrame d) (afterFrame d) b) hp
      (polyPack (polyFirstFrame.comp polyFirstFrame) polyAfterFrame)
      (polyFirstFrame.comp polyAfterFrame)
  unfold pairs
  apply polyAllF _ (polyPack hg hl) hl
  exact hrow

/-- **The triple check runs in polynomial time.** Write
$\delta(u) = (\mathrm{true}, u_1, \dots, \mathrm{true}, u_n, \mathrm{false})$ for the
self-delimiting form of a bit string $u = (u_1, \dots, u_n)$. For a bit string $s$, let
$\mathrm{first}(s)$ be the payload of the first self-delimiting frame of $s$ and $\mathrm{after}(s)$
the bit string after that frame: $\mathrm{first}(\delta(u) r) = u$ and
$\mathrm{after}(\delta(u) r) = r$ for all bit strings $u$ and $r$, and when $s$ has no complete
first frame, that is, when $s$ is $(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k)$ or
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k, \mathrm{true})$ for some $k \ge 0$ and bits
$q_1, \dots, q_k$, $\mathrm{first}(s) = (q_1, \dots, q_k)$ and $\mathrm{after}(s)$ is empty. Let $p$
map quadruples of bit strings to Booleans such that the map $s \mapsto p(c_s, a_s, b_s, d_s)$ is
polynomial-time computable, where $c_s = \mathrm{first}(\mathrm{first}(s))$,
$a_s = \mathrm{first}(\mathrm{after}(\mathrm{first}(s)))$,
$b_s = \mathrm{after}(\mathrm{after}(\mathrm{first}(s)))$ and $d_s = \mathrm{after}(s)$; on
$s = \delta(\delta(c) \delta(a) b) d$ it takes the value $p(c, a, b, d)$. Let
$\mathrm{triples}_p(c, x)$ be true exactly when $x = \delta(x_1) \cdots \delta(x_m)$ for some
$m \ge 0$ and bit strings $x_1, \dots, x_m$ with $p(c, x_i, x_j, x_l)$ true for
$1 \le i, j, l \le m$, and false otherwise. If $G$ and $L$ are polynomial-time computable maps from
bit strings to bit strings, then the map $s \mapsto \mathrm{triples}_p(G(s), L(s))$ is
polynomial-time computable. Polynomial-time computability refers to the canonical bitstring
encodings of bit strings and Booleans.

Source: derived here. -/
public theorem polyTriples {p : List Bool → List Bool → List Bool → List Bool → Bool}
    (hp : IsPolyTime fun s => p (firstFrame (firstFrame s))
      (firstFrame (afterFrame (firstFrame s))) (afterFrame (afterFrame (firstFrame s)))
      (afterFrame s)) {G L : List Bool → List Bool} (hg : IsPolyTime G) (hl : IsPolyTime L) :
    IsPolyTime fun s => triples p (G s) (L s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hin : IsPolyTime fun s => allF
      (fun t g => p (firstFrame t) (firstFrame (afterFrame t)) (afterFrame (afterFrame t)) g)
      (delimit (firstFrame (firstFrame s)) ++
        (delimit (firstFrame (afterFrame (firstFrame s))) ++ afterFrame s))
      (afterFrame (afterFrame (firstFrame s))) :=
    polyAllF (P := fun t g =>
        p (firstFrame t) (firstFrame (afterFrame t)) (afterFrame (afterFrame t)) g) hp
      (polyPack (hF.comp hF) (polyPack ((hF.comp hA).comp hF) hA)) ((hF.comp hA).comp hA)
  have hmid : IsPolyTime fun s => allF (fun d b => allF
      (fun t g => p (firstFrame t) (firstFrame (afterFrame t)) (afterFrame (afterFrame t)) g)
      (delimit (firstFrame d) ++ (delimit (firstFrame (afterFrame d)) ++ b))
      (afterFrame (afterFrame d)))
      (delimit (firstFrame (firstFrame s)) ++
        (delimit (afterFrame s) ++ afterFrame (firstFrame s)))
      (afterFrame (firstFrame s)) :=
    polyAllF hin (polyPack (hF.comp hF) (polyPack hA (hF.comp hA))) (hF.comp hA)
  unfold triples
  exact polyAllF hmid (polyPack hg hl) hl

private theorem polyCheck {ok : List Bool → Bool}
    (hok : ∀ {G : List Bool → List Bool}, IsPolyTime G → IsPolyTime fun s => ok (G s))
    {N G B D L : List Bool → List Bool} (hn : IsPolyTime N) (hg : IsPolyTime G)
    (hb : IsPolyTime B) (hd : IsPolyTime D) (hl : IsPolyTime L) :
    IsPolyTime fun s => check ok (N s) (G s) (B s) (D s) (L s) := by
  have hE := polyFirstFrame.comp polyFirstFrame
  have hu := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  have hv := (polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame
  have hr := polyAfterFrame.comp polyFirstFrame
  have hs := polyAfterFrame.comp polyAfterFrame
  have hp : IsPolyTime fun s => compatible (firstFrame (firstFrame s)) (afterFrame (firstFrame s))
      (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyJoined hE hu hv)
      (polyNotB (polyNatEq hu hs))) (combine Bool.or (polyNotB (polyNatEq hu hr))
        (polyNatEq hv hs))) (combine Bool.or (combine Bool.or (polyNotB (polyNatEq hv hs))
          (polyNatEq hu hr)) (polyJoined hE hu hr))
  have hk := polyNotB (polyNatEq hb (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polySimple hn hg) hk) (hok hg)) (polySimple hn hl))
      (polyNatAdd hb hd hn)) (polyFrameCountEq hd hl)) (polyPairs hp hg hl)

private theorem polyVerify {ok : List Bool → Bool}
    (hok : ∀ {G : List Bool → List Bool}, IsPolyTime G → IsPolyTime fun s => ok (G s)) :
    IsPolyTime (verifyWith ok) := by
  have hbits : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hbits
  have hw := polyAfterFrame.comp hbits
  have he : PolyDecodable (List (ℕ × ℕ)) :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_prod he polyDecodable_nat)
  have hwit := polyDecodable_prod polyDecodable_nat he
  have ht := hx.comp polyAfterFrame
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hwit _ hw))
    (polyCheck hok (hx.comp polyFirstFrame) (ht.comp polyFirstFrame) (ht.comp polyAfterFrame)
      (hw.comp polyFirstFrame) (hw.comp polyAfterFrame))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun ⟨x, w⟩ => ?_
  have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [verifyWith, enc, Function.comp_apply, afterFrame_delimit, firstFrame_delimit,
    unframeBits_encode]

/-! ### The certificate length and NP membership -/

-- Every redirection is an input edge in one of its two orientations.
private theorem short_links {x : List Bool} (hx : bitDecode x = some (n, E, K))
    (hw : GraphColoring.WellFormed (n, R, n)) (hp : ∀ e ∈ R, ∀ f ∈ R, Compatible E e f) :
    (bitEncode (R.length, R)).length ≤ 20 * (x.length + 1) ^ 2 := by
  have hsub : R.toFinset ⊆ (E ++ E.map Prod.swap).toFinset := by
    intro e he
    have h := List.mem_toFinset.mp he
    apply List.mem_toFinset.mpr
    rcases (hp e h e h).1 with ha | ha
    · exact List.mem_append_left _ ha
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ha, rfl⟩)
  have hlen := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  rw [List.toFinset_card_of_nodup hw.1, List.length_append, List.length_map] at hlen
  dsimp only at hlen
  have hE : E.length ≤ x.length := decoded_middle_list_length_le hx
  have hr : R.length ≤ 2 * x.length := by omega
  have hn := size_decodeNat_le (firstFrame x)
  rw [Option.some.inj (decode_pair_fields hx).1] at hn
  have hf := length_frames x
  have hsum := List.sum_le_length_nsmul
    (R.map fun e => 4 * e.1.size + 2 * e.2.size + 3) (6 * (x.length + 1) + 3) (by
      intro m hm
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      have hu := Nat.size_le_size (hw.2 e he).1.le
      have hv := Nat.size_le_size (hw.2 e he).2.1.le
      dsimp only at hu hv
      omega)
  simp only [List.length_map, smul_eq_mul] at hsum
  change (delimit (bitEncode R.length) ++ bitEncode R).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
    GraphColoring.Verification.encoded_pairs_length]
  have hd : R.length.size ≤ R.length := Nat.size_le.mpr Nat.lt_two_pow_self
  nlinarith [Nat.mul_le_mul_right (6 * (x.length + 1) + 3) hr]

/-- **NP membership from an edge-list check.** Let $P$ be a property of PARTITION INTO CLIQUES
instances $(n, E, K)$ (vertex count $n$, edge list $E$, bound $K$), and let $\mathrm{ok}$ map bit
strings to Booleans so that, for every polynomial-time map $G$ on bit strings, the map
$s \mapsto \mathrm{ok}(G(s))$ runs in polynomial time. Suppose that whenever a bit string decodes to
a list $E$ of pairs that is a simple edge list on the vertices $0, \dots, n - 1$, $\mathrm{ok}$
accepts it exactly when $P(n, E, K)$ holds, for every $K$. Let $D$ be a decision problem on bit
strings that rejects every bit string not decoding to an instance, and accepts a bit string
decoding to an instance $i$ exactly when $i$ is a well-formed PARTITION INTO CLIQUES instance (a
simple edge list on $n$ vertices and $1 \le K \le n$) with $P(i)$ whose vertices split into at most
$K$ cliques. Then $D$ belongs to NP.

Source: derived here. -/
public theorem mem_NP_of_edgeCheck {P : PartitionIntoCliquesInstance → Prop}
    {ok : List Bool → Bool}
    (hpoly : ∀ {G : List Bool → List Bool}, IsPolyTime G → IsPolyTime fun s => ok (G s))
    (hok : ∀ {n K : ℕ} {E : List (ℕ × ℕ)} {G : List Bool}, bitDecode G = some E →
      GraphColoring.WellFormed (n, E, n) → (ok G = true ↔ P (n, E, K)))
    {D : DecisionProblem}
    (hdec : ∀ x i, bitDecode (α := PartitionIntoCliquesInstance) x = some i →
      (D x = true ↔ (PartitionIntoCliques.WellFormed i ∧ P i) ∧ PartitionIntoCliquesFeasible i))
    (hnone : ∀ x, bitDecode (α := PartitionIntoCliquesInstance) x = none → D x = false) :
    D ∈ Cslib.Complexity.NP := by
  -- The certificate redirects `n - K` vertices to representatives of their blocks.
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, verifyWith ok, polyVerify hpoly, fun x => ?_⟩
  cases hx : bitDecode (α := PartitionIntoCliquesInstance) x with
  | none => simp [hnone x hx, verifyWith, hx]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    rw [hdec x _ hx]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨R, hr, heq, hp⟩ := links_of_feasible hw.1.2 hf
      refine ⟨bitEncode (R.length, R), ?_, (verify_iff hok hx (bitDecode_bitEncode _)).mpr
        ⟨hw, hr, heq, rfl, hp⟩⟩
      simpa using short_links hx hr hp
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := ℕ × List (ℕ × ℕ)) w with
      | none => simp [verifyWith, hw] at hv
      | some t =>
        obtain ⟨d, R⟩ := t
        obtain ⟨hi, hr, heq, -, hp⟩ := (verify_iff hok hx hw).mp hv
        exact ⟨hi, feasible_of_links hr heq hp⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesSparseCertificate
