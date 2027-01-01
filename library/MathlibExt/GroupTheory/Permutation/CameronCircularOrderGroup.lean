/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Permutation.CircularOrder
public import MathlibExt.GroupTheory.Permutation.HighlyHomogeneous
public import MathlibExt.GroupTheory.Permutation.PointwiseTopology
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.Order.Circular
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Topology.Constructions

/-!
# Cameron circular-order group

The automorphism group of a countably infinite dense circular order is closed in the topology of
pointwise convergence and highly homogeneous.
-/

@[expose] public section

namespace MetaMathlibExt.CameronCircularOrderGroupWanted

section Cut

variable {α : Type*} [CircularOrder α] {p a b c : α}

private theorem sbtw_or_sbtw (hab : a ≠ b) (ha : a ≠ p) (hb : b ≠ p) :
    sbtw p a b ∨ sbtw p b a := by
  by_contra! h
  rw [← btw_iff_not_sbtw, ← btw_iff_not_sbtw] at h
  rcases h.1.antisymm h.2.cyclic_right with h | h | h
  exacts [hab h.symm, ha h, hb h.symm]

/-- The cut at `p`: the points other than `p` are linearly ordered, with `a < b` when
`sbtw p a b`, that is, when going around from `p` one meets `a` before `b`. -/
private noncomputable instance cutLinearOrder (p : α) : LinearOrder {a : α // a ≠ p} :=
  letI r (a b : {a : α // a ≠ p}) : Prop := sbtw p a.val b.val
  haveI : IsStrictTotalOrder _ r :=
    { trichotomous a b ha hb := by
        by_contra h
        exact (sbtw_or_sbtw (Subtype.coe_injective.ne h) a.2 b.2).elim ha hb
      irrefl _ := sbtw_irrefl_right
      trans _ _ _ := sbtw_trans_right }
  haveI := Classical.decRel r
  linearOrderOfSTO r

/-- Going once around the circle from `p`, with `p` itself met first, one meets `a` before `b`. -/
private def Before (p a b : α) : Prop := a = p ∧ b ≠ p ∨ sbtw p a b

private theorem Before.sbtw (h : Before p a b) (h' : Before p b c) : sbtw a b c := by
  rcases h with ⟨rfl, hb⟩ | h <;> rcases h' with ⟨rfl, -⟩ | h'
  exacts [(hb rfl).elim, h', (sbtw_irrefl_left_right h).elim,
    (sbtw_trans_right h'.cyclic_left h.cyclic_right).cyclic_right]

private theorem before_or_before (h : a ≠ b) : Before p a b ∨ Before p b a := by
  by_cases ha : a = p
  · exact .inl (.inl ⟨ha, fun hb => h (ha.trans hb.symm)⟩)
  by_cases hb : b = p
  · exact .inr (.inl ⟨hb, ha⟩)
  · exact (sbtw_or_sbtw h ha hb).imp .inr .inr

private theorem sbtw_iff_before : sbtw a b c ↔
    Before p a b ∧ Before p b c ∨ Before p b c ∧ Before p c a ∨ Before p c a ∧ Before p a b := by
  refine ⟨fun h => ?_, ?_⟩
  · have hab : a ≠ b := by rintro rfl; exact sbtw_irrefl_left h
    have hbc : b ≠ c := by rintro rfl; exact sbtw_irrefl_right h
    have hca : c ≠ a := by rintro rfl; exact sbtw_irrefl_left_right h
    rcases before_or_before (p := p) hab with h1 | h1 <;>
      rcases before_or_before (p := p) hbc with h2 | h2 <;>
      rcases before_or_before (p := p) hca with h3 | h3
    exacts [.inl ⟨h1, h2⟩, .inl ⟨h1, h2⟩, .inr (.inr ⟨h3, h1⟩),
      (h.not_sbtw (h3.sbtw h2).cyclic_left).elim, .inr (.inl ⟨h2, h3⟩),
      (h.not_sbtw (h1.sbtw h3).cyclic_right).elim, (h.not_sbtw (h2.sbtw h1)).elim,
      (h.not_sbtw (h2.sbtw h1)).elim]
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
    exacts [h.sbtw h', (h.sbtw h').cyclic_right, (h.sbtw h').cyclic_left]

/-- A set of `k` points that does not contain `p` is the image of an order embedding of `Fin k`
into the cut at `p`. -/
private theorem exists_orderEmbedding {s : Finset α} {k : ℕ} (hk : s.card = k)
    (hp : p ∉ s) : ∃ e : Fin k ↪o {a : α // a ≠ p}, ∀ a, a ∈ s ↔ ∃ i, (e i).val = a := by
  classical
  have h : (s.subtype (· ≠ p)).card = k := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem fun a ha => ne_of_mem_of_not_mem ha hp, hk]
  refine ⟨(s.subtype (· ≠ p)).orderEmbOfFin h, fun a => ⟨fun ha => ?_, ?_⟩⟩
  · obtain ⟨i, hi⟩ := ((s.subtype (· ≠ p)).range_orderEmbOfFin h).ge
      (Finset.mem_subtype.2 ha : (⟨a, ne_of_mem_of_not_mem ha hp⟩ : {a : α // a ≠ p}) ∈ _)
    exact ⟨i, congrArg Subtype.val hi⟩
  · rintro ⟨i, rfl⟩
    exact Finset.mem_subtype.1 (Finset.orderEmbOfFin_mem _ h i)

end Cut

/-- In a nonempty countable dense linear order without a least or a greatest element, any two
strictly increasing sequences of the same finite length are matched, term by term, by some order
automorphism. -/
private theorem exists_orderIso_apply_eq {L : Type*} [LinearOrder L] [Countable L]
    [DenselyOrdered L] [NoMinOrder L] [NoMaxOrder L] [Nonempty L] {k : ℕ} (s t : Fin k ↪o L) :
    ∃ F : L ≃o L, ∀ i, F (s i) = t i := by
  cases nonempty_encodable L
  let f₀ : Order.PartialIso L L := ⟨Finset.univ.image fun i => (s i, t i), by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact (s.strictMono.cmp_map_eq i j).trans (t.strictMono.cmp_map_eq i j).symm⟩
  let D : L ⊕ L → Order.Cofinal (Order.PartialIso L L) :=
    Sum.elim (Order.PartialIso.definedAtLeft L) (Order.PartialIso.definedAtRight L)
  let I := Order.idealOfCofinals f₀ D
  have key {a b a' b' : L} (h : ∃ f ∈ I, (a, b) ∈ f.val) (h' : ∃ f ∈ I, (a', b') ∈ f.val) :
      cmp a a' = cmp b b' := by
    obtain ⟨⟨f, hf, h⟩, g, hg, h'⟩ := And.intro h h'
    obtain ⟨m, _, fm, gm⟩ := I.directed _ hf _ hg
    exact m.prop (a, _) (fm h) (a', _) (gm h')
  let F a := Order.PartialIso.funOfIdeal a I (Order.cofinal_meets_idealOfCofinals _ D (.inl a))
  let G b := Order.PartialIso.invOfIdeal b I (Order.cofinal_meets_idealOfCofinals _ D (.inr b))
  refine ⟨.ofCmpEqCmp (fun a => F a) (fun b => G b) fun a b => key (F a).2 (G b).2, fun i => ?_⟩
  have h := key (F (s i)).2
    ⟨f₀, Order.mem_idealOfCofinals _ _, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  exact (cmp_eq_eq_iff _ _).1 (h.symm.trans (cmp_self_eq_eq _))

/--
**The automorphism group of a countably infinite dense circular order is closed and highly
homogeneous.** Let $\alpha$ be a countably infinite set with a circular order, and write
$\operatorname{btw}(a, b, c)$ when $b$ lies between $a$ and $c$ going around from $a$ to $c$.
Suppose the circular order is dense: for all distinct $a, b \in \alpha$ there is some
$c \in \alpha$, different from $a$ and $b$, with $\operatorname{btw}(a, c, b)$. Then the group of
permutations $\sigma$ of $\alpha$ such that $\operatorname{btw}(a, b, c)$ holds if and only if
$\operatorname{btw}(\sigma(a), \sigma(b), \sigma(c))$ holds, for all $a, b, c \in \alpha$, is
closed in the topology of pointwise convergence on the permutations of $\alpha$, where $\alpha$
carries the discrete topology, and it is highly homogeneous: for every natural number $k$ it has
a single orbit on the $k$-element subsets of $\alpha$.

Source: Daniele A. Gewurz and Francesca Merola, "Sequences realized as Parker vectors of
oligomorphic permutation groups," JIS 6,
https://cs.uwaterloo.ca/journals/JIS/VOL6/Gewurz/gewurz22.tex, lines 331–359, source SHA-256
aa62fa83a5a0944c6903374ab69e7ab8d597622de49c86684e44b75f76baca21, cited-span SHA-256
81f32b07c6496d97cbe329c5facf9480104f4afa49b8dfc347b1fd6b1e4f93c4.
Interpretation boundary: only Cameron group C is asserted, with standard countable dense infinite
circular-order hypotheses, not exhaustive classification, uniqueness, or conjugacy.

Proves `Wanted` entry `circularOrderAutSubgroup_isClosed_and_highlyHomogeneous`.
-/
theorem circularOrderAutSubgroup_isClosed_and_highlyHomogeneous
    {α : Type*} [DecidableEq α] [Countable α] [Infinite α] [CircularOrder α]
    (hdense : ∀ a b : α, a ≠ b → ∃ c : α, c ≠ a ∧ c ≠ b ∧ btw a c b) :
    @IsClosed (Equiv.Perm α) (Equiv.Perm.pointwiseTopology (α := α))
      ↑(MetaMathlibExt.circularOrderAutSubgroup α) ∧
      MetaMathlibExt.IsHighlyHomogeneous (MetaMathlibExt.circularOrderAutSubgroup α) := by
  constructor
  · let : TopologicalSpace (Equiv.Perm α) := Equiv.Perm.pointwiseTopology
    let : TopologicalSpace α := ⊥
    have : DiscreteTopology α := ⟨rfl⟩
    have h (a : α) : Continuous fun σ : Equiv.Perm α => σ a :=
      (continuous_apply a).comp continuous_induced_dom
    change IsClosed {σ : Equiv.Perm α | ∀ a b c, btw a b c ↔ btw (σ a) (σ b) (σ c)}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c =>
      (isClosed_discrete {p : α × α × α | btw a b c ↔ btw p.1 p.2.1 p.2.2}).preimage
        ((h a).prodMk ((h b).prodMk (h c)))
  -- Given two `k`-element sets, cut the circle at a point `p` outside both.
  refine fun k => ⟨fun x y => ?_⟩
  obtain ⟨p, hp⟩ := Infinite.exists_notMem_finset (x.val ∪ y.val)
  rw [Finset.mem_union, not_or] at hp
  have hd {a b : α} (h : a ≠ b) : ∃ c, sbtw a c b := by
    obtain ⟨c, hca, hcb, hc⟩ := hdense a b h
    refine ⟨c, hc.sbtw_of_not_btw fun h' => ?_⟩
    rcases hc.antisymm h' with h' | h' | h'
    exacts [hca h'.symm, hcb h', h h'.symm]
  -- The cut at `p` is a nonempty dense linear order without endpoints.
  have : DenselyOrdered {a : α // a ≠ p} := ⟨fun a b (hab : sbtw p a.val b.val) => by
    obtain ⟨c, hc⟩ := hd (a := a.val) (b := b.val) fun h =>
      sbtw_irrefl_right (h ▸ hab : sbtw p b.val b.val)
    have hpc : sbtw p a.val c := (sbtw_trans_right hc hab.cyclic_left).cyclic_right
    exact ⟨⟨c, by rintro rfl; exact sbtw_irrefl_left_right hpc⟩, hpc, hab.trans_left hc⟩⟩
  have : NoMinOrder {a : α // a ≠ p} := ⟨fun a => by
    obtain ⟨c, hc⟩ := hd a.2.symm
    exact ⟨⟨c, by rintro rfl; exact sbtw_irrefl_left hc⟩, hc⟩⟩
  have : NoMaxOrder {a : α // a ≠ p} := ⟨fun a => by
    obtain ⟨c, hc⟩ := hd a.2
    exact ⟨⟨c, by rintro rfl; exact sbtw_irrefl_right hc⟩, hc.cyclic_right⟩⟩
  have : Nonempty {a : α // a ≠ p} := (exists_ne p).elim fun a ha => ⟨⟨a, ha⟩⟩
  -- An automorphism `F` of the cut matches the two sets. Extend it to the circle by fixing `p`.
  obtain ⟨s, hs⟩ := exists_orderEmbedding x.prop hp.1
  obtain ⟨t, ht⟩ := exists_orderEmbedding y.prop hp.2
  obtain ⟨F, hF⟩ := exists_orderIso_apply_eq s t
  let σ : Equiv.Perm α := Equiv.Perm.ofSubtype F.toEquiv
  have hσp : σ p = p := Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp)
  have hσ (a : {a : α // a ≠ p}) : σ a.val = (F a).val :=
    Equiv.Perm.ofSubtype_apply_coe F.toEquiv a
  have hσi (a : α) : σ a = p ↔ a = p := σ.injective.eq_iff' hσp
  -- The extension preserves the order around the circle from `p`, hence circular betweenness.
  have hB (a b : α) : Before p a b ↔ Before p (σ a) (σ b) := by
    rcases eq_or_ne a p with rfl | ha
    · simp [Before, hσp, hσi, sbtw_irrefl_left]
    rcases eq_or_ne b p with rfl | hb
    · simp [Before, hσp, hσi, ha, sbtw_irrefl_left_right]
    · simp only [Before, hσi, ha, false_and, false_or]
      rw [hσ ⟨a, ha⟩, hσ ⟨b, hb⟩]
      exact (F.lt_iff_lt (x := ⟨a, ha⟩) (y := ⟨b, hb⟩)).symm
  refine ⟨⟨σ, fun a b c => ?_⟩, Subtype.ext (Finset.ext fun b => ?_)⟩
  · rw [btw_iff_not_sbtw, btw_iff_not_sbtw, sbtw_iff_before (p := p), sbtw_iff_before (p := p),
      hB c b, hB b a, hB a c]
  · change b ∈ x.val.image σ ↔ _
    have h (i : Fin k) : σ (s i).val = (t i).val := by rw [hσ, hF]
    simp only [Finset.mem_image, hs, ht]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (h i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, h i⟩

end MetaMathlibExt.CameronCircularOrderGroupWanted
