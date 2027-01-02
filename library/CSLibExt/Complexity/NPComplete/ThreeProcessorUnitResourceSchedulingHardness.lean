/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorUnitResourceSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# SAT reduces to RESOURCE CONSTRAINED SCHEDULING with three processors and unit resources

This module proves `satDec_polyManyOneRed_threeProcessorUnitResourceScheduling`. The reduction
composes the SAT to 3-COLOR reduction `Cslib.Complexity.Karp.reduceCol`, its conversion
`GraphColoring.Transducer.convF` to GRAPH COLORING instances, and a map from these to scheduling
instances.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitResourceScheduling

open BitstringEncoding Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open GraphColoring (GraphColoringInstance)
open ResourceConstrainedScheduling (ResourceConstrainedSchedulingInstance Task running req bound)

/-! ### Clauses as tasks -/

section Clauses

variable {X : Type} [DecidableEq X]

-- A clause is a list of literals; the literal `(x, b)` says that the variable `x` has value `b`.
private abbrev Clause (X : Type) := List (X × Bool)

-- The pairs of clauses, each clause with its position in the list.
private def pairs (cs : List (Clause X)) : List ((Clause X × ℕ) × (Clause X × ℕ)) :=
  cs.zipIdx ×ˢ cs.zipIdx

-- The clause at position `t` needs the resource of a pair of clauses when it belongs to the pair
-- and the two clauses have no common literal.
private def need (t : ℕ) (p : (Clause X × ℕ) × (Clause X × ℕ)) : ℕ :=
  if (p.1.1 ∩ p.2.1).isEmpty && (decide (t = p.1.2) || decide (t = p.2.2)) then 1 else 0

-- One task for each clause and one unit resource for each pair of clauses, so that two clauses
-- without a common literal are never processed at the same time.
private def ofClauses (cs : List (Clause X)) (D : ℕ) : ResourceConstrainedSchedulingInstance :=
  (3, (pairs cs).length, (pairs cs).map fun _ => 1,
    cs.zipIdx.map fun t => (pairs cs).map (need t.2), D)

-- The clause of a task.
private def clauseAt (cs : List (Clause X)) (D : ℕ) (t : Task (ofClauses cs D)) : Clause X :=
  cs[t.val]'(by simpa [ofClauses] using t.isLt)

private theorem mem_pairs {cs : List (Clause X)} {D : ℕ} {p : (Clause X × ℕ) × (Clause X × ℕ)} :
    p ∈ pairs cs ↔ ∃ s t : Task (ofClauses cs D),
      p = ((clauseAt cs D s, s.val), (clauseAt cs D t, t.val)) := by
  obtain ⟨⟨c, i⟩, d, j⟩ := p
  simp only [pairs, List.mem_product, List.mk_mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h'
    exact ⟨⟨i, by simpa [ofClauses] using hi⟩, ⟨j, by simpa [ofClauses] using hj⟩, rfl⟩
  · rintro ⟨s, t, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
    simp [clauseAt]

private theorem dec_ofClauses (cs : List (Clause X)) (D : ℕ) (hcs : cs ≠ []) (hD : 0 < D) :
    threeProcessorUnitResourceSchedulingDec (bitEncode (ofClauses cs D)) = true ↔
      ∃ σ : Task (ofClauses cs D) → ℕ, (∀ t, σ t < D) ∧
        (∀ u, (Finset.univ.filter fun t => σ t = u).card ≤ 3) ∧
        ∀ s t, s ≠ t → σ s = σ t → ∃ l ∈ clauseAt cs D s, l ∈ clauseAt cs D t := by
  have hrun (σ : Task (ofClauses cs D) → ℕ) (u : ℕ) :
      running (ofClauses cs D) σ u = Finset.univ.filter fun t => σ t = u := by
    ext t
    simp only [running, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hreq (t : Task (ofClauses cs D)) (k : ℕ) (hk : k < (pairs cs).length) :
      req (ofClauses cs D) t k = need t (pairs cs)[k] := by
    have ht : t.val < cs.length := by simpa [ofClauses] using t.isLt
    simp [req, ofClauses, ht, hk]
  have hbound (k : ℕ) (hk : k < (pairs cs).length) : bound (ofClauses cs D) k = 1 := by
    simp [bound, ofClauses, hk]
  have wf : WellFormed (ofClauses cs D) := by
    refine ⟨⟨Nat.succ_pos 2, ?_, by simp [ofClauses], by simp [ofClauses], fun row hrow => ?_, hD⟩,
      rfl, by simp [ofClauses]⟩
    · have := List.length_pos_iff.mpr hcs
      simp only [ofClauses, pairs, List.length_product, List.length_zipIdx]
      positivity
    · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hrow
      refine ⟨by simp [ofClauses], fun k (hk : k < (pairs cs).length) => ?_⟩
      have : need t.2 (pairs cs)[k] ≤ 1 := by
        unfold need
        split <;> omega
      simpa [ofClauses, hk] using this
  -- The resource of a pair stays within its bound at time `u` unless both tasks of the pair, being
  -- distinct and without a common literal, run then.
  have huse (σ : Task (ofClauses cs D) → ℕ) (u k : ℕ) (hk : k < (pairs cs).length)
      (s t : Task (ofClauses cs D))
      (hp : (pairs cs)[k] = ((clauseAt cs D s, s.val), (clauseAt cs D t, t.val))) :
      ∑ x ∈ running (ofClauses cs D) σ u, req (ofClauses cs D) x k ≤ bound (ofClauses cs D) k ↔
        (clauseAt cs D s ∩ clauseAt cs D t = [] → σ s = u → σ t = u → s = t) := by
    rw [hbound k hk, hrun, Finset.sum_congr rfl fun x _ => hreq x k hk, hp]
    simp only [need, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, smul_eq_mul, mul_one,
      add_zero, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff, Fin.val_inj,
      Finset.card_le_one_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    grind
  simp only [threeProcessorUnitResourceSchedulingDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [and_iff_right wf]
  refine exists_congr fun σ => and_congr Iff.rfl (and_congr (by simp only [hrun]; rfl) ?_)
  constructor
  · intro h s t hst he
    by_contra hc
    obtain ⟨k, hk, hp⟩ := List.mem_iff_getElem.mp (mem_pairs.mpr ⟨s, t, rfl⟩)
    exact hst ((huse σ _ k hk s t hp).mp (h _ k hk) (List.eq_nil_iff_forall_not_mem.mpr fun l hl =>
      hc ⟨l, List.mem_inter_iff.mp hl⟩) he rfl)
  · intro h u k hk
    obtain ⟨s, t, hp⟩ := mem_pairs.mp (List.getElem_mem hk)
    refine (huse σ u k hk s t hp).mpr fun hnil hs ht => ?_
    by_contra hst
    obtain ⟨l, hl⟩ := h s t hst (hs.trans ht.symm)
    exact List.not_mem_nil (hnil ▸ List.mem_inter_iff.mpr hl)

/-! ### Satisfiable formulas -/

-- The formula with the clauses `φ` holds under some assignment of values to the variables.
private def Sat (φ : List (Clause X)) : Prop := ∃ v : X → Bool, ∀ c ∈ φ, ∃ l ∈ c, v l.1 = l.2

-- The clause saying that `x` has some value.
private def taut (x : X) : Clause X := [(x, true), (x, false)]

omit [DecidableEq X] in
private theorem mem_taut {x : X} {l : X × Bool} : l ∈ taut x ↔ l.1 = x := by
  obtain ⟨y, b⟩ := l
  cases b <;> simp [taut]

private theorem countP_map_le_one {ι : Type} {is : List ι} (his : is.Nodup) (f : ι → Clause X)
    (l : X × Bool) (h : ∀ i ∈ is, ∀ j ∈ is, l ∈ f i → l ∈ f j → i = j) :
    (is.map f).countP (fun c => decide (l ∈ c)) ≤ 1 := by
  classical
  rw [List.countP_map]
  refine (his.card_eq_countP (P := fun i => l ∈ f i)).symm.trans_le (Finset.card_le_one.mpr ?_)
  simp only [Finset.mem_filter, List.mem_toFinset]
  exact fun i hi j hj => h i hi.1 j hj.1 hi.2 hj.2

private theorem card_filter_clauseAt (cs : List (Clause X)) (D : ℕ) (l : X × Bool) :
    (Finset.univ.filter fun t => l ∈ clauseAt cs D t).card =
      cs.countP fun c => decide (l ∈ c) := by
  have h : List.ofFn (clauseAt cs D) = cs :=
    List.ext_getElem (by simp [ofClauses]) fun i _ _ => by simp [clauseAt]
  conv_rhs => rw [← h, List.countP_ofFn]
  simp

-- There is one time slot for each variable `x`, marked by the clause `taut x`. The clauses of `φ`
-- in that slot all have the same literal of `x`.
private theorem dec_ofClauses_taut (xs : List X) (φ : List (Clause X)) (hx : xs ≠ [])
    (hxs : xs.Nodup) (hvar : ∀ c ∈ φ, ∀ l ∈ c, l.1 ∈ xs)
    (hclash : ∀ c ∈ φ, ∀ d ∈ φ, ∀ x, (x, true) ∈ c → (x, false) ∈ d → ∀ l ∈ c, l ∉ d)
    (hocc : ∀ l, φ.countP (fun c => decide (l ∈ c)) ≤ 2) :
    threeProcessorUnitResourceSchedulingDec
      (bitEncode (ofClauses (xs.map taut ++ φ) xs.length)) = true ↔ Sat φ := by
  rw [dec_ofClauses _ _ (by simp [hx]) (List.length_pos_iff.mpr hx)]
  set cs := xs.map taut ++ φ with hcs
  constructor
  · rintro ⟨σ, hD, -, hσ⟩
    let τ (j : Fin xs.length) : Task (ofClauses cs xs.length) :=
      ⟨j, by simp [ofClauses, hcs]; omega⟩
    let ρ (i : Fin φ.length) : Task (ofClauses cs xs.length) :=
      ⟨xs.length + i, by simp [ofClauses, hcs]⟩
    have hτ (j) : clauseAt cs xs.length (τ j) = taut xs[j] := by simp [clauseAt, τ, hcs]
    have hρ (i) : clauseAt cs xs.length (ρ i) = φ[i] := by simp [clauseAt, ρ, hcs]
    have hinj : Function.Injective fun j => (⟨σ (τ j), hD _⟩ : Fin xs.length) := by
      intro i j hij
      by_contra hne
      obtain ⟨l, hl, hl'⟩ := hσ (τ i) (τ j) (by simpa [τ, Fin.ext_iff] using hne) (Fin.mk.inj hij)
      rw [hτ, mem_taut] at hl hl'
      exact hne (Fin.ext (hxs.getElem_inj_iff.mp (hl.symm.trans hl')))
    have hslot (t) : ∃ j, σ (τ j) = σ t := by
      obtain ⟨j, hj⟩ := Finite.surjective_of_injective hinj ⟨σ t, hD t⟩
      exact ⟨j, Fin.mk.inj hj⟩
    -- The literal that a clause shares with the clause `taut x` of its slot.
    have hpick (i) : ∃ l ∈ φ[i], ∃ j, xs[j] = l.1 ∧ σ (τ j) = σ (ρ i) := by
      obtain ⟨j, hj⟩ := hslot (ρ i)
      obtain ⟨l, hl, hl'⟩ := hσ (τ j) (ρ i) (by simp [τ, ρ, Fin.ext_iff]; omega) hj
      rw [hτ, mem_taut] at hl
      exact ⟨l, hρ i ▸ hl', j, hl.symm, hj⟩
    choose p hp j hj hjσ using hpick
    have hcons (i i') (h : (p i).1 = (p i').1) (ht : (p i).2 = true) : (p i').2 = true := by
      by_contra hf
      have hslot' : j i = j i' :=
        Fin.ext (hxs.getElem_inj_iff.mp ((hj i).trans (h.trans (hj i').symm)))
      have hne : ρ i ≠ ρ i' := fun he => hf (by
        obtain rfl : i = i' := by simpa [ρ, Fin.ext_iff] using he
        exact ht)
      obtain ⟨l, hl, hl'⟩ := hσ _ _ hne (by rw [← hjσ, hslot', hjσ])
      rw [hρ] at hl hl'
      exact hclash _ (List.getElem_mem _) _ (List.getElem_mem _) (p i).1 (ht ▸ hp i)
        (h ▸ Bool.eq_false_iff.mpr hf ▸ hp i') l hl hl'
    classical
    refine ⟨fun x => decide (∃ i, p i = (x, true)), fun c hc => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
    refine ⟨p i, hp i, ?_⟩
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact ⟨fun ⟨i', h⟩ => hcons i' i (by rw [h]) (by rw [h]), fun h => ⟨i, Prod.ext rfl h⟩⟩
  · rintro ⟨v, hv⟩
    have hpick (t) : ∃ l ∈ clauseAt cs xs.length t, v l.1 = l.2 ∧ l.1 ∈ xs := by
      have ht : clauseAt cs xs.length t ∈ cs := List.getElem_mem _
      rcases List.mem_append.mp ht with h | h
      · obtain ⟨x, hx, he⟩ := List.mem_map.mp h
        exact ⟨(x, v x), by rw [← he, mem_taut], rfl, hx⟩
      · obtain ⟨l, hl, hv⟩ := hv _ h
        exact ⟨l, hl, hv, hvar _ h l hl⟩
    choose p hp hpv hpx using hpick
    have heq (s t) (h : xs.idxOf (p s).1 = xs.idxOf (p t).1) : p s = p t := by
      have h₁ := (List.idxOf_inj (hpx s)).mp h
      exact Prod.ext h₁ ((hpv s).symm.trans ((congrArg v h₁).trans (hpv t)))
    refine ⟨fun t => xs.idxOf (p t).1, fun t => List.idxOf_lt_length_iff.mpr (hpx t), fun u => ?_,
      fun s t _ h => ⟨p s, hp s, heq s t h ▸ hp t⟩⟩
    rcases (Finset.univ.filter fun t => xs.idxOf (p t).1 = u).eq_empty_or_nonempty with h | ⟨s, hs⟩
    · simp [h]
    · calc
        _ ≤ (Finset.univ.filter fun t => p s ∈ clauseAt cs xs.length t).card := by
          refine Finset.card_le_card fun t ht => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ht ⊢
          exact heq s t (hs.trans ht.symm) ▸ hp t
        _ ≤ 1 + 2 := by
          rw [card_filter_clauseAt, hcs, List.countP_append]
          exact add_le_add (countP_map_le_one hxs _ _ fun x _ y _ h h' =>
            (mem_taut.mp h).symm.trans (mem_taut.mp h')) (hocc _)

end Clauses

/-! ### The formula of an edge list -/

section Graph

-- The variable `(w, k, i)` says that the vertex `w` has the color `k`. The clause that chooses the
-- color of `w` uses the row `i = 0`, and the clauses of the edge at position `j` use `i = j + 1`.
-- With a row for each edge, every literal occurs in at most two clauses.
private abbrev Var := ℕ × ℕ × ℕ

-- The ends of the edges, and the vertex `0`, so that the list is not empty.
private def verts (es : List (ℕ × ℕ)) : List ℕ := (0 :: es.flatMap fun e => [e.1, e.2]).dedup

-- The variables with a vertex of `es`, a color and a row below `r`.
private def vars (es : List (ℕ × ℕ)) (r : ℕ) : List Var :=
  verts es ×ˢ List.range 3 ×ˢ List.range r

-- The vertex `w` has one of the three colors.
private def pick (w : ℕ) : Clause Var := [((w, 0, 0), true), ((w, 1, 0), true), ((w, 2, 0), true)]

-- What `x` says in its row also holds in the next row.
private def carry (x : Var) : Clause Var := [(x, false), ((x.1, x.2.1, x.2.2 + 1), true)]

-- For `p = ((e, i), k)`: the ends of the edge `e` at position `i` do not both have the color `k`.
private def separate (p : ((ℕ × ℕ) × ℕ) × ℕ) : Clause Var :=
  [((p.1.1.1, p.2, p.1.2 + 1), false), ((p.1.1.2, p.2, p.1.2 + 1), false)]

private def formula (es : List (ℕ × ℕ)) : List (Clause Var) :=
  (verts es).map pick ++ (vars es es.length).map carry ++
    (es.zipIdx ×ˢ List.range 3).map separate

variable {r w k i : ℕ} {es : List (ℕ × ℕ)}

private theorem mem_verts {e : ℕ × ℕ} (he : e ∈ es) : e.1 ∈ verts es ∧ e.2 ∈ verts es := by
  grind [verts, List.mem_dedup]

private theorem mem_vars : (w, k, i) ∈ vars es r ↔ w ∈ verts es ∧ k < 3 ∧ i < r := by
  simp [vars]

private theorem nodup_vars : (vars es r).Nodup :=
  (List.nodup_dedup _).product (List.nodup_range.product List.nodup_range)

private theorem forall_formula {P : Clause Var → Prop} : (∀ c ∈ formula es, P c) ↔
    (∀ w ∈ verts es, P (pick w)) ∧
      (∀ w k i, w ∈ verts es → k < 3 → i < es.length → P (carry (w, k, i))) ∧
        ∀ e i k, es[i]? = some e → k < 3 → P (separate ((e, i), k)) := by
  simp only [formula, List.forall_mem_append, List.forall_mem_map, List.mem_range, Prod.forall,
    List.mem_product, mem_vars, List.mk_mem_zipIdx_iff_getElem?, and_imp, and_assoc]

private theorem sat_formula : Sat (formula es) ↔ ∃ c, ColProper c es := by
  simp only [Sat, forall_formula]
  constructor
  · rintro ⟨v, hpick, hcarry, hsep⟩
    have hcol (w : ℕ) : ∃ k : Fin 3, w ∈ verts es → v (w, k, 0) = true := by
      by_cases hw : w ∈ verts es
      · simpa [Fin.exists_fin_succ, pick, hw] using hpick w hw
      · exact ⟨0, fun h => absurd h hw⟩
    choose c hc using hcol
    have hrow (w : ℕ) (hw : w ∈ verts es) (i : ℕ) (hi : i ≤ es.length) :
        v (w, c w, i) = true := by
      induction i with
      | zero => exact hc w hw
      | succ i ih => simpa [carry, ih (by omega)] using hcarry w (c w) i hw (c w).isLt hi
    refine ⟨c, fun e he heq => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    have h₁ := hrow _ (mem_verts he).1 (i + 1) hi
    have h₂ := hrow _ (mem_verts he).2 (i + 1) hi
    rw [← heq] at h₂
    simpa [separate, h₁, h₂] using hsep _ i (c es[i].1) (List.getElem?_eq_getElem hi) (c _).isLt
  · rintro ⟨c, hc⟩
    refine ⟨fun x => decide ((c x.1).val = x.2.1), fun w _ => ?_, fun w k i _ _ _ => ?_,
      fun e i k he _ => ?_⟩
    · have := (c w).isLt
      simp [pick]
      omega
    · by_cases h : (c w).val = k <;> simp [carry, h]
    · have := hc e (List.mem_of_getElem? he)
      by_cases h : (c e.1).val = k
      · have : (c e.2).val ≠ k := fun h' => this (Fin.ext (h.trans h'.symm))
        simp [separate, this]
      · simp [separate, h]

private theorem fst_mem_vars : ∀ c ∈ formula es, ∀ l ∈ c, l.1 ∈ vars es (es.length + 1) := by
  rw [forall_formula]
  refine ⟨fun w hw => ?_, fun w k i hw hk hi => ?_, fun e i k he hk => ?_⟩
  · simp [pick, mem_vars, hw]
  · simp [carry, mem_vars, hw, hk, hi, hi.le]
  · have hi := (List.getElem?_eq_some_iff.mp he).1
    simp [separate, mem_vars, mem_verts (List.mem_of_getElem? he), hk, hi]

private theorem disjoint_of_clash : ∀ c ∈ formula es, ∀ d ∈ formula es, ∀ x, (x, true) ∈ c →
    (x, false) ∈ d → ∀ l ∈ c, l ∉ d := by
  simp only [forall_formula]
  refine ⟨fun _ _ => ⟨?_, ?_, ?_⟩, fun _ _ _ _ _ _ => ⟨?_, ?_, ?_⟩,
    fun _ _ _ _ _ => ⟨?_, ?_, ?_⟩⟩ <;> simp [pick, carry, separate] <;> grind

private theorem countP_formula (l : Var × Bool) :
    (formula es).countP (fun c => decide (l ∈ c)) ≤ 2 := by
  obtain ⟨⟨w, k, i⟩, b⟩ := l
  have h₁ := countP_map_le_one (List.nodup_dedup _) pick ((w, k, i), b) (is := verts es)
    fun a _ a' _ h h' => by simp [pick] at h h'; grind
  have h₂ := countP_map_le_one nodup_vars carry ((w, k, i), b) (is := vars es es.length)
    fun a _ a' _ h h' => by simp [carry] at h h'; grind
  have hn : es.zipIdx.Nodup := .of_map _ (List.nodup_zipIdx_map_snd es)
  have h₃ := countP_map_le_one (hn.product List.nodup_range) separate ((w, k, i), b)
    (is := es.zipIdx ×ˢ List.range 3) fun ⟨⟨e, j⟩, q⟩ ha ⟨⟨e', j'⟩, q'⟩ ha' h h' => by
      simp only [List.mem_product, List.mk_mem_zipIdx_iff_getElem?] at ha ha'
      simp [separate] at h h'
      grind
  rw [formula, List.countP_append, List.countP_append]
  cases b with
  | false =>
    have : ((verts es).map pick).countP (fun c => decide (((w, k, i), false) ∈ c)) = 0 := by
      simp [pick]
    omega
  | true =>
    have : ((es.zipIdx ×ˢ List.range 3).map separate).countP
        (fun c => decide (((w, k, i), true) ∈ c)) = 0 := by
      simp [separate]
    omega

-- The scheduling instance of a graph, made from its list of edges alone: the number of vertices is
-- written in binary, and there may be too many to list.
private def fromGraph (g : GraphColoringInstance) : ResourceConstrainedSchedulingInstance :=
  let xs := vars g.2.1 (g.2.1.length + 1)
  ofClauses (xs.map taut ++ formula g.2.1) xs.length

private theorem dec_fromGraph {g : GraphColoringInstance} (hg : GraphColoring.WellFormed g)
    (h3 : g.2.2 = 3) : threeProcessorUnitResourceSchedulingDec (bitEncode (fromGraph g)) =
      GraphColoring.graphColoringDec (bitEncode g) := by
  have hb : ∀ e ∈ g.2.1, e.1 < g.1 ∧ e.2 < g.1 ∧ e.1 ≠ e.2 := fun e he =>
    have h := hg.2 e he; ⟨h.1, h.2.1, h.2.2.1⟩
  have hx : (0, 0, 0) ∈ vars g.2.1 (g.2.1.length + 1) := by simp [mem_vars, verts]
  rw [Bool.eq_iff_iff, GraphColoring.graphColoringDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  rw [and_iff_right hg, GraphColoring.GraphColoringFeasible, h3, GraphColoring.Graph,
    colorable_iff_exists_colProper hb, ← sat_formula]
  exact dec_ofClauses_taut _ _ (List.ne_nil_of_mem hx) nodup_vars fst_mem_vars disjoint_of_clash
    countP_formula

end Graph

/-! ### Polynomial time -/

-- `fun_prop` proves these from the definitions, once each product of lists is written as a flat map
-- and the range of `m + 1` as the range of `m` followed by `m`.
section PolynomialTime

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

@[local fun_prop]
private theorem polyNeed [DecidableEq β] {t : α → ℕ} {p : α → (Clause β × ℕ) × (Clause β × ℕ)}
    (ht : PolyRaw t) (hp : PolyRaw p) : PolyRaw fun a => need (t a) (p a) := by
  simp only [need, List.inter_def, List.elem_eq_mem]
  exact .ite (by fun_prop) (.const 1) (.const 0)

@[local fun_prop]
private theorem polyOfClauses [DecidableEq β] {cs : α → List (Clause β)} {D : α → ℕ}
    (hcs : PolyRaw cs) (hD : PolyRaw D) : PolyRaw fun a => ofClauses (cs a) (D a) := by
  simp only [ofClauses, pairs, SProd.sprod, List.product]
  fun_prop

private theorem polyFromGraph : PolyRaw fromGraph := by
  unfold fromGraph formula vars verts taut pick carry separate
  simp only [SProd.sprod, List.product, List.range_succ]
  fun_prop

end PolynomialTime

/-! ### The reduction -/

open GraphColoring.Hardness GraphColoring.Transducer

/-- **SAT reduces to RESOURCE CONSTRAINED SCHEDULING for three processors and unit resources.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Błażewicz, Lenstra and Rinnooy Kan (1983); Garey and
Johnson (1979), [SS10], [GT11]. -/
public theorem satDec_polyManyOneRed_threeProcessorUnitResourceScheduling :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeProcessorUnitResourceSchedulingDec := by
  obtain ⟨F, hF, henc⟩ := polyFromGraph
  refine ⟨F ∘ convF ∘ reduceCol, (isPolyTime_reduceCol.comp isPolyTime_convF).comp hF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hw := wellFormed_target fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx, convF_encodeE,
    henc, dec_fromGraph hw rfl, graphColoringDec_target hb]

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitResourceScheduling
