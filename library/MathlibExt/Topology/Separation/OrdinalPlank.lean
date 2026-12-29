/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Mathlib.SetTheory.Ordinal.Topology
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic

/-! # Separating the terminal edges of a deleted ordinal plank -/

public noncomputable section

open Set Function Ordinal Cardinal Order Topology Filter
open scoped Ordinal Cardinal

namespace OrdinalPlank

universe u
variable {a b : Ordinal.{u}}

/-- **Ordinal rectangle with its top corner removed.**

Take the pairs $(x,y)$ of ordinals with $x\le\alpha$, $y\le\beta$ other than
$(\alpha,\beta)$. The subtype uses the product of the ordinary ordinal order topologies.
This definition makes sense even when the endpoints are not limit ordinals.

Source: Generalized here from the classical deleted Tychonoff plank, as defined by
R. Leek, [*Convergence properties and compactifications*](https://arxiv.org/pdf/1412.8701),
proof of Theorem 2.7, p. 6, for $(\alpha,\beta)=(\omega,\omega_1)$. -/
@[expose] def carrier (a b : Ordinal.{u}) : Set (Ordinal.{u} × Ordinal.{u}) :=
  {p | p.1 ≤ a ∧ p.2 ≤ b ∧ (p.1 < a ∨ p.2 < b)}

local notation "P(" a "," b ")" => carrier a b
local notation "H(" a "," b ")" => Set.ofPred (fun p : P(a,b) ↦ Prod.snd (Subtype.val p) = b)
local notation "V(" a "," b ")" => Set.ofPred (fun p : P(a,b) ↦ Prod.fst (Subtype.val p) = a)

/-- **The two terminal edges are disjoint and closed in the punctured rectangle.**

The edge at $y=\beta$ and the edge at $x=\alpha$ are closed relative to the deleted plank.
They are disjoint: their only intersection in the full rectangle is the deleted corner.
No cofinality condition is needed for these facts.

Source: The classical edges are specified by R. Leek,
[*Convergence properties and compactifications*](https://arxiv.org/pdf/1412.8701), §2.1,
p. 6. The relative closedness statement for general endpoints is derived here. -/
theorem edges (a b : Ordinal.{u}) : IsClosed H(a,b) ∧ IsClosed V(a,b) ∧ Disjoint H(a,b) V(a,b) := by
  exact ⟨isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const,
    isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const,
    disjoint_left.mpr fun p hy hx ↦ p.prop.2.2.elim (fun lt ↦ lt.ne hx) (fun lt ↦ lt.ne hy)⟩

private lemma chain (a : Ordinal.{u}) : ∃ f : a.cof.ord.ToType → Ordinal.{u}, StrictMono f ∧
    (∀ i, f i < a) ∧ ∀ x < a, ∃ i, x ≤ f i := by
  obtain ⟨s, cof, et⟩ := Ordinal.exists_ord_cof_eq a.ToType
  have et' : typeLT a.cof.ord.ToType = typeLT s := by
    simpa only [type_toType, cof_toType] using et.symm
  obtain ⟨iso⟩ := Ordinal.type_eq.mp et'
  let e : a.cof.ord.ToType ≃o s := OrderIso.ofRelIsoLT iso
  let f (i : a.cof.ord.ToType) := ((e i).val.toOrd).val
  refine ⟨f,
    fun i j lt ↦ ToType.mk.symm.strictMono (show (e i).val < (e j).val from e.strictMono lt),
    fun i ↦ (e i).val.toOrd.prop, ?_⟩
  intro x hx; obtain ⟨z, zs, le⟩ := cof (ToType.mk ⟨x, hx⟩)
  obtain ⟨i, eq⟩ := e.surjective ⟨z, zs⟩; refine ⟨i, ?_⟩
  change x ≤ (e i).val.toOrd.val; rw [eq]; exact (ToType.mk.le_iff_le.mp
    (show ToType.mk ⟨x, hx⟩ ≤ ToType.mk z.toOrd by simpa using le))

private lemma tail {o : Ordinal.{u}} (ho : IsSuccLimit o) {S : Set (Iic o)} (op : IsOpen S)
    (mem : (⟨o, mem_Iic.mpr le_rfl⟩ : Iic o) ∈ S) : ∃ c < o, ∀ t : Iic o, c < t.val → t ∈ S := by
  obtain ⟨U, hU, e⟩ := isOpen_induced_iff.mp op
  have n : U ∈ 𝓝[≤] o := mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (show o ∈ U from
    (show (⟨o, mem_Iic.mpr le_rfl⟩ : Iic o) ∈ Subtype.val ⁻¹' U by rw [e]; exact mem)))
  obtain ⟨c, hc, sub⟩ := (nhdsLE_basis_of_exists_lt (show ∃ z, z < o from ⟨0, ho.pos⟩)).mem_iff.mp n
  refine ⟨c, hc, fun t ht ↦ ?_⟩; rw [← e]; exact sub ⟨ht, t.prop⟩

private def row {a b x : Ordinal.{u}} (hx : x < a) (y : Iic b) : P(a,b) :=
  ⟨(x, y), hx.le, y.prop, Or.inl hx⟩
private def col {a b y : Ordinal.{u}} (hy : y < b) (x : Iic a) : P(a,b) :=
  ⟨(x, y), x.prop, hy.le, Or.inr hy⟩
private lemma row_cont {x : Ordinal.{u}} (hx : x < a) : Continuous (row (b := b) hx) :=
  (continuous_const.prodMk continuous_subtype_val).subtype_mk _
private lemma col_cont {y : Ordinal.{u}} (hy : y < b) : Continuous (col (a := a) hy) :=
  (continuous_subtype_val.prodMk continuous_const).subtype_mk _

private lemma mismatch (ha : IsSuccLimit a) (hb : IsSuccLimit b) (lt : a.cof < b.cof) :
    ¬ SeparatedNhds H(a,b) V(a,b) := by
  rintro ⟨U, W, ou, ow, hu, hw, dis⟩
  obtain ⟨f, _, bd, co⟩ := chain a
  have rows (i) := tail hb (ou.preimage (row_cont (bd i)))
    (hu (show row (bd i) ⟨b, mem_Iic.mpr le_rfl⟩ ∈ H(a,b) from rfl))
  choose c cb inside using rows
  have hi : (⨆ i, c i) < b := Ordinal.iSup_lt_of_lt_cof (by simpa using lt) cb
  have v := hb.succ_lt hi
  obtain ⟨d, da, full⟩ := tail ha (ow.preimage (col_cont v))
    (hw (show col v ⟨a, mem_Iic.mpr le_rfl⟩ ∈ V(a,b) from rfl))
  obtain ⟨i, di⟩ := co _ (ha.succ_lt da)
  exact disjoint_left.mp dis (inside i ⟨_, v.le⟩ ((Ordinal.le_iSup c i).trans_lt (lt_succ _)))
    (full ⟨_, (bd i).le⟩ ((lt_succ d).trans_le di))

private lemma flip {U W : Set P(b,a)} (sep : SeparatedNhds U W) :
    let g : P(a,b) → P(b,a) := fun p ↦ ⟨p.val.swap, p.prop.2.1, p.prop.1, p.prop.2.2.symm⟩
    SeparatedNhds (g ⁻¹' U) (g ⁻¹' W) :=
  sep.preimage ((continuous_swap.comp continuous_subtype_val).subtype_mk _)

private lemma balanced (eq : a.cof = b.cof) : SeparatedNhds H(a,b) V(a,b) := by
  obtain ⟨f, mf, af, cf⟩ := chain a
  have bg : ∃ g : a.cof.ord.ToType → Ordinal.{u}, StrictMono g ∧
      (∀ i, g i < b) ∧ ∀ x < b, ∃ i, x ≤ g i := by rw [eq]; exact chain b
  obtain ⟨g, mg, bg, cg⟩ := bg
  let U := ⋃ i, {p : P(a,b) | p.val.1 ≤ f i ∧ g i < p.val.2}
  let W := ⋃ i, {p : P(a,b) | f i < p.val.1 ∧ p.val.2 ≤ g i}
  have cx : Continuous (fun p : P(a,b) ↦ p.val.1) := continuous_fst.comp continuous_subtype_val
  have cy : Continuous (fun p : P(a,b) ↦ p.val.2) := continuous_snd.comp continuous_subtype_val
  refine ⟨U, W,
    isOpen_iUnion (fun i ↦ (SuccOrder.isOpen_Iic.preimage cx).inter (isOpen_Ioi.preimage cy)),
    isOpen_iUnion (fun i ↦ (isOpen_Ioi.preimage cx).inter (SuccOrder.isOpen_Iic.preimage cy)),
    ?_, ?_, ?_⟩
  · intro p e; obtain ⟨i, hi⟩ := cf _ (p.prop.2.2.resolve_right (not_lt_of_ge (le_of_eq e.symm)))
    exact mem_iUnion.mpr ⟨i, hi, (bg i).trans_le (le_of_eq e.symm)⟩
  · intro p e; obtain ⟨i, hi⟩ := cg _ (p.prop.2.2.resolve_left (not_lt_of_ge (le_of_eq e.symm)))
    exact mem_iUnion.mpr ⟨i, (af i).trans_le (le_of_eq e.symm), hi⟩
  · apply disjoint_left.mpr; intro p u w; obtain ⟨i, hi, hj⟩ := mem_iUnion.mp u
    obtain ⟨j, hf, hg⟩ := mem_iUnion.mp w
    rcases le_total i j with l | l
    · exact hf.not_ge (hi.trans (mf.monotone l))
    · exact hj.not_ge (hg.trans (mg.monotone l))

/-- **Open separation of the two edges detects equal cofinalities.**

For nonzero limit ordinals $\alpha,\beta$, the two terminal edges of the deleted rectangle
have disjoint open neighborhoods if and only if their cofinalities agree.
This criterion excludes successor (isolated) endpoints and concerns ordinary open
neighborhoods, not the disjointness of their closures.

Source: Cofinality criterion derived here. R. Leek,
[*Convergence properties and compactifications*](https://arxiv.org/pdf/1412.8701), §2.1,
p. 6, specifies the classical deleted plank and its two edges for $(\omega,\omega_1)$. -/
theorem open_separation (ha : IsSuccLimit a) (hb : IsSuccLimit b) :
    SeparatedNhds H(a,b) V(a,b) ↔ a.cof = b.cof := by
  refine ⟨fun s ↦ le_antisymm ?_ ?_, balanced⟩
  · exact not_lt.mp (fun lt ↦ mismatch hb ha lt (flip s.symm))
  · exact not_lt.mp (fun lt ↦ mismatch ha hb lt s)

private lemma strips {a b : Ordinal.{u}} (ac : a.cof = ℵ₀) (bc : b.cof = ℵ₀) :
    IsSigmaCompact P(a,b) := by
  obtain ⟨f, _, fa, cf⟩ := chain a; obtain ⟨g, _, gb, cg⟩ := chain b
  have : Countable a.cof.ord.ToType := mk_le_aleph0_iff.mp (by simp [ac])
  have : Countable b.cof.ord.ToType := mk_le_aleph0_iff.mp (by simp [bc])
  let L (i : a.cof.ord.ToType) := Icc 0 (f i) ×ˢ Icc 0 b
  let R (j : b.cof.ord.ToType) := Icc 0 a ×ˢ Icc 0 (g j)
  have eq : P(a,b) = (⋃ i, L i) ∪ ⋃ j, R j := by
    ext p; constructor
    · rintro ⟨x, y, lt | lt⟩
      · obtain ⟨i, hi⟩ := cf _ lt
        exact Or.inl (mem_iUnion.mpr ⟨i, ⟨bot_le, hi⟩, bot_le, y⟩)
      · obtain ⟨j, hj⟩ := cg _ lt
        exact Or.inr (mem_iUnion.mpr ⟨j, ⟨bot_le, x⟩, bot_le, hj⟩)
    · rintro (h | h)
      · obtain ⟨i, h⟩ := mem_iUnion.mp h
        exact ⟨h.1.2.trans (fa i).le, h.2.2, Or.inl (h.1.2.trans_lt (fa i))⟩
      · obtain ⟨j, h⟩ := mem_iUnion.mp h
        exact ⟨h.1.2, h.2.2.trans (gb j).le, Or.inr (h.2.2.trans_lt (gb j))⟩
  obtain ⟨K, hK, cK⟩ := isSigmaCompact_iUnion_of_isCompact L
    (fun _ ↦ isCompact_Icc.prod isCompact_Icc)
  obtain ⟨T, hT, cT⟩ := isSigmaCompact_iUnion_of_isCompact R
    (fun _ ↦ isCompact_Icc.prod isCompact_Icc)
  exact ⟨fun n ↦ K n ∪ T n, fun n ↦ (hK n).union (hT n), by rw [iUnion_union_distrib, cK, cT, eq]⟩

/-- **Common adherence arbitrarily far out in an uncountable-cofinality plank.**

Assume each endpoint has uncountable cofinality, excluding zero and successor endpoints.
For *every* pair
of open neighborhoods of the two terminal edges and every lower pair of bounds $c<\alpha$,
$d<\beta$, there is an interior point $(x,y)$ with $c<x<\alpha$ and $d<y<\beta$ in both
relative closures. The assertion is about the closures, not the neighborhoods themselves.

Source: Cofinal common-adherence statement derived here. R. Leek,
[*Convergence properties and compactifications*](https://arxiv.org/pdf/1412.8701), §2.1,
p. 6, supplies the classical plank and edge notation only, not this uncountable case. -/
theorem common_adherence (ac : ℵ₀ < a.cof) (bc : ℵ₀ < b.cof)
    {U W : Set P(a,b)} (ou : IsOpen U) (ow : IsOpen W)
    (hu : H(a,b) ⊆ U) (hw : V(a,b) ⊆ W) {c d : Ordinal.{u}} (ca : c < a) (db : d < b) :
    ∃ z : P(a,b), z.val.1 ∈ Ioo c a ∧ z.val.2 ∈ Ioo d b ∧ z ∈ closure U ∧ z ∈ closure W := by
  have ha := one_lt_cof_iff.mp (one_lt_aleph0.trans ac)
  have hb := one_lt_cof_iff.mp (one_lt_aleph0.trans bc)
  have rows (i : Iio a) := tail hb (ou.preimage (row_cont i.prop))
    (hu (show row i.prop ⟨b, mem_Iic.mpr le_rfl⟩ ∈ H(a,b) from rfl))
  have cols (j : Iio b) := tail ha (ow.preimage (col_cont j.prop))
    (hw (show col j.prop ⟨a, mem_Iic.mpr le_rfl⟩ ∈ V(a,b) from rfl))
  choose u ub inU using rows; choose w wa inW using cols
  let nx (p : Iio a × Iio b) : Iio a :=
    ⟨succ (max p.1.val (w p.2)), ha.succ_lt (max_lt p.1.prop (wa p.2))⟩
  let ny (p : Iio a × Iio b) : Iio b :=
    ⟨succ (max p.2.val (u (nx p))), hb.succ_lt (max_lt p.2.prop (ub (nx p)))⟩
  let z : ℕ → Iio a × Iio b := Nat.rec (⟨c, ca⟩, ⟨d, db⟩) (fun _ p ↦ (nx p, ny p))
  let x (n : ℕ) := (z n).1.val; let y (n : ℕ) := (z n).2.val
  have sx (n : ℕ) : x n < x (n+1) := (le_max_left ..).trans_lt (lt_succ _)
  have sy (n : ℕ) : y n < y (n+1) := (le_max_left ..).trans_lt (lt_succ _)
  let X := ⨆ n, x n; let Y := ⨆ n, y n
  have xa : X < a := Ordinal.lift_iSup_lt_of_lt_cof (by simpa using ac) fun n ↦ (z n).1.prop
  have yb : Y < b := Ordinal.lift_iSup_lt_of_lt_cof (by simpa using bc) fun n ↦ (z n).2.prop
  let Z := row xa ⟨Y, yb.le⟩
  have tx : Tendsto x atTop (𝓝 X) := tendsto_atTop_ciSup (strictMono_nat_of_lt_succ sx).monotone
    ⟨a, forall_mem_range.mpr fun n ↦ (z n).1.prop.le⟩
  have ty : Tendsto y atTop (𝓝 Y) := tendsto_atTop_ciSup (strictMono_nat_of_lt_succ sy).monotone
    ⟨b, forall_mem_range.mpr fun n ↦ (z n).2.prop.le⟩
  have Xnext := tx.comp (tendsto_add_atTop_nat 1); have Ynext := ty.comp (tendsto_add_atTop_nat 1)
  refine ⟨Z, ⟨(sx 0).trans_le (Ordinal.le_iSup x 1), xa⟩,
    ⟨(sy 0).trans_le (Ordinal.le_iSup y 1), yb⟩, ?_, ?_⟩
  · have bound (n) : y n ≤ b := le_of_lt (show y n < b from (z n).2.prop)
    let seq (n : ℕ) : P(a,b) := row (z (n+1)).1.prop ⟨y (n+1), bound (n+1)⟩
    have cv : Tendsto seq atTop (𝓝 Z) := tendsto_subtype_rng.mpr (Xnext.prodMk_nhds Ynext)
    apply mem_closure_of_tendsto cv; exact Eventually.of_forall fun n ↦
      inU (z (n+1)).1 ⟨_, bound (n+1)⟩ ((le_max_right ..).trans_lt (lt_succ _))
  · have bound (n) : x n ≤ a := le_of_lt (show x n < a from (z n).1.prop)
    let seq (n : ℕ) : P(a,b) := col (z n).2.prop ⟨x (n+1), bound (n+1)⟩
    have cv : Tendsto seq atTop (𝓝 Z) := tendsto_subtype_rng.mpr (Xnext.prodMk_nhds ty)
    apply mem_closure_of_tendsto cv; exact Eventually.of_forall fun n ↦
      inW (z n).2 ⟨_, bound (n+1)⟩ ((le_max_right ..).trans_lt (lt_succ _))

private lemma normal_of_countable (ac : a.cof = ℵ₀) (bc : b.cof = ℵ₀) : NormalSpace P(a,b) := by
  let := isLindelof_iff_lindelofSpace.mp (strips ac bc).isLindelof; infer_instance

private lemma shrink_edges [NormalSpace P(a,b)] : ∃ U W : Set P(a,b), IsOpen U ∧ IsOpen W ∧
    H(a,b) ⊆ U ∧ V(a,b) ⊆ W ∧ Disjoint (closure U) (closure W) := by
  obtain ⟨ch, cv, d⟩ := edges a b
  obtain ⟨U, W, ou, ow, hu, hw, dis⟩ := normal_separation ch cv d
  obtain ⟨I, oi, hi, subI⟩ := normal_exists_closure_subset ch ou hu
  obtain ⟨J, oj, hj, subJ⟩ := normal_exists_closure_subset cv ow hw
  exact ⟨I, J, oi, oj, hi, hj, dis.mono subI subJ⟩

/-- **Separation by neighborhoods with disjoint closures requires two countable cofinalities.**

Suppose $\alpha$ and $\beta$ are nonzero limit ordinals, excluding successor endpoints.
In their deleted plank there are open neighborhoods of the two terminal edges with disjoint
closures in the plank exactly when both endpoint cofinalities are countably infinite.

Source: Relative closed-neighborhood criterion derived here. R. Leek,
[*Convergence properties and compactifications*](https://arxiv.org/pdf/1412.8701), §2.1, p. 6,
describes the two edges of the classical deleted Tychonoff plank. -/
theorem closed_separation (ha : IsSuccLimit a) (hb : IsSuccLimit b) :
    (∃ U W : Set P(a,b), IsOpen U ∧ IsOpen W ∧ H(a,b) ⊆ U ∧ V(a,b) ⊆ W ∧
      Disjoint (closure U) (closure W)) ↔ a.cof = ℵ₀ ∧ b.cof = ℵ₀ := by
  constructor
  · rintro ⟨U, W, ou, ow, hu, hw, d⟩
    have same := (open_separation ha hb).mp ⟨U,W,ou,ow,hu,hw,d.mono subset_closure subset_closure⟩
    have le : ℵ₀ ≤ a.cof := aleph0_le_cof_iff.mpr (one_lt_cof_iff.mpr ha)
    have eq : a.cof = ℵ₀ := by
      apply le_antisymm _ le; apply le_of_not_gt; intro gt
      obtain ⟨z, _, _, p, q⟩ := common_adherence gt (same ▸ gt) ou ow hu hw ha.pos hb.pos
      exact disjoint_left.mp d p q
    exact ⟨eq, same.symm.trans eq⟩
  · rintro ⟨ac, bc⟩; let := normal_of_countable ac bc; exact shrink_edges

/-- **Normality of the whole deleted ordinal plank.**

For nonzero limit endpoints, the deleted plank is normal if and only if *both* endpoint
cofinalities are countably infinite. No successor-endpoint case is asserted.

Source: General normality test derived here. Nonnormality of the deleted Tychonoff plank for
$(\omega,\omega_1)$ is classical; R. Leek, [*Convergence properties and compactifications*](https://arxiv.org/pdf/1412.8701),
proof of Theorem 2.7 and §2.1, p. 6, describes that space and its edges. -/
theorem normality (ha : IsSuccLimit a) (hb : IsSuccLimit b) :
    NormalSpace P(a,b) ↔ a.cof = ℵ₀ ∧ b.cof = ℵ₀ :=
  ⟨fun _ ↦ (closed_separation ha hb).mp shrink_edges, fun h ↦ normal_of_countable h.1 h.2⟩

/-- **Lindelöfness and σ-compactness of the deleted ordinal plank.**

For nonzero limit ordinals $\alpha$ and $\beta$, the deleted plank is Lindelöf exactly
when both cofinalities are countably infinite. The same condition characterizes
$\sigma$-compactness. There is no countability requirement on the cardinalities of the
ordinal intervals themselves, and the result does not concern isolated endpoints.

Source: Covering tests derived here. R. Leek,
[*Convergence properties and compactifications*](https://arxiv.org/pdf/1412.8701), proof of
Theorem 2.7, p. 6, identifies the classical $\omega$-by-$\omega_1$ deleted plank. -/
theorem covering (ha : IsSuccLimit a) (hb : IsSuccLimit b) :
    (LindelofSpace P(a,b) ↔ a.cof = ℵ₀ ∧ b.cof = ℵ₀) ∧
    (SigmaCompactSpace P(a,b) ↔ a.cof = ℵ₀ ∧ b.cof = ℵ₀) := by
  have lind : LindelofSpace P(a,b) → a.cof = ℵ₀ ∧ b.cof = ℵ₀ := fun _ ↦
    (normality ha hb).mp inferInstance
  exact ⟨⟨lind, fun ⟨ac, bc⟩ ↦ isLindelof_iff_lindelofSpace.mp (strips ac bc).isLindelof⟩,
    ⟨fun _ ↦ lind inferInstance,
      fun ⟨ac, bc⟩ ↦ isSigmaCompact_iff_sigmaCompactSpace.mp (strips ac bc)⟩⟩

end OrdinalPlank
