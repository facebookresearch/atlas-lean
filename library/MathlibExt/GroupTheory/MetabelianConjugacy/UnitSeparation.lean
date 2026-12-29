/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MetabelianConjugacy.EliminationSteps

/-!
# Separation of units in finitely presented commutative rings

Independence tests for coordinate units, with valuations for the nonintegral case.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.MetabelianConjugacy.Internal

noncomputable section

open FreeAbelianGroup (of)
variable {A M G I J : Type} [CommGroup A] [AddCommGroup M] [Group G]

namespace OrbitReduction

open PolynomialSearch
variable {B : Type} [AddCommGroup B] [Module (Pol I) B]
variable {s t : List I} {x y z : B}
variable (K : Submodule (Pol I) (Row I J))

namespace ExtraVariable

variable {D : Type} [AddCommGroup D] [Module (Pol (Option I)) D]
variable {D' : Type} [AddCommGroup D'] [Module (Pol I) D']

namespace Eliminate

variable {R E H : Type} [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup H] [Module R H]
variable (T : Module.End R E) (U : Submodule R E)
variable [DecidableEq I]

section Ann

variable {V D : Type} [AddCommGroup V] [Module (Pol I) V]

section Contract

/-- Over a Noetherian ring, let `T` be injective with range disjoint from the finitely
generated `W`, and suppose `U ≤ window T W k`. For some `d`, intersecting the window of
`U` of length `d+1` with `window T W k` gives a submodule of the window of length `d`. -/
private theorem tail_stable [IsNoetherianRing R] (inj : Function.Injective T)
    (W : Submodule R E) (hw : Disjoint W (LinearMap.range T)) (fg : W.FG)
    (k : ℕ) (hk : U ≤ window T W k) :
    ∃ d : ℕ, window T U (d+1) ⊓ window T W k ≤ window T U d := by
  have fin (n : ℕ) : (window T W n).FG := by
    induction n with
    | zero => rw [window]; exact Submodule.fg_bot
    | succ n ih => rw [window]; exact fg.sup (ih.map T)
  let P := window T W k
  have hno := isNoetherian_of_fg_of_noetherian P (fin k)
  let C (n : ℕ) := (window T U n).comap P.subtype
  have hm : Monotone C := fun _ _ h => Submodule.comap_mono (window_mono T U h)
  obtain ⟨d,hd⟩ := monotone_stabilizes_iff_noetherian.mpr hno ⟨C,hm⟩
  refine ⟨d,?_⟩
  rintro x ⟨hx,hp⟩
  have h : (⟨x,hp⟩ : P) ∈ C (d+1) := hx
  rw [← show C d = C (d+1) from hd _ (Nat.le_succ _)] at h
  exact h

private theorem reduce_tail (inj : Function.Injective T) (W : Submodule R E)
    (hw : Disjoint W (LinearMap.range T)) (k : ℕ) (hk : U ≤ window T W k) (d : ℕ)
    (hd : window T U (d+1) ⊓ window T W k ≤ window T U d) :
    ∀ n, window T U n ⊓ window T W k ≤ window T U d := by
  intro n
  induction n with
  | zero => rw [window]; exact inf_le_left.trans bot_le
  | succ n ih =>
    rintro x ⟨hx,hp⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := (window_mem T U n).mp hx
    have ht : T b ∈ window T W k := by
      simpa using (window T W k).sub_mem hp (hk ha)
    have hb' := cancel_window T inj W hw 1 k (x := b) (by
      rw [pow_one]; exact window_mono T W (by omega : k ≤ 1+k) ht)
    exact hd ⟨(window_mem T U d).mpr ⟨a,ha,b,ih ⟨hb,hb'⟩,rfl⟩,hp⟩

/-- The polynomial code of the constant one. -/
def oneCode : Scalar I := [([],(),true)]

private def low (s : List I) (i : I) (L : List (Scalar I)) :=
  window (shift s i) (slices i s (oneCode :: L)) (width (oneCode :: L))

private theorem low_bounds (s : List I) (i : I) (L : List (Scalar I)) :
    sp s row L ≤ low s i L ∧ sp s row [oneCode] ≤ low s i L := by
  have h : sp s row (oneCode :: L) ≤ low s i L := by
    apply slices_bound
    intro z hz
    exact Nat.lt_succ_of_le (List.single_le_sum (fun n _ => Nat.zero_le n) _
      (List.mem_map_of_mem (f := fun z : Term I Unit => z.1.length) hz))
  rw [show oneCode :: L = [oneCode] ++ L from rfl,sp_add] at h
  exact (sup_le_iff.mp h).symm

private def contract (s : List I) (i : I) (L M : List (Scalar I)) : Prop :=
  ∀ x, x ∈ sp s row M ↔ x ∈ sp (i :: s) row L ∧ x ∈ sp s row [oneCode]

private theorem contract_exists [Finite I] (s : List I) (i : I) (hi : i ∉ s) (L : List (Scalar I)) :
    ∃ M, contract s i L M := by
  classical
  let A := sp s row L
  let W := slices i s (oneCode :: L)
  let k := width (oneCode :: L)
  let T : Module.End (scalars s) (Row I Unit) := shift s i
  have fg : W.FG := Submodule.fg_span ((List.finite_toSet _).image _)
  obtain ⟨hA,hB⟩ := low_bounds s i L
  have hdj := slices_disjoint i s hi (oneCode :: L)
  obtain ⟨d,hd⟩ := tail_stable T A (shift_inj s i) W hdj fg k hA
  let V := window T A d ⊓ sp s row [oneCode]
  have hfin : (sp s row [oneCode] : Submodule (scalars s) (Row I Unit)).FG :=
    Submodule.fg_span ((List.finite_toSet _).image _)
  have hn := isNoetherian_of_fg_of_noetherian _ hfin
  have hfg : V.FG := by
    let B : Submodule (scalars s) (Row I Unit) := sp s row [oneCode]
    have h := (IsNoetherian.noetherian (V.comap B.subtype)).map B.subtype
    rwa [Submodule.map_comap_eq,Submodule.range_subtype,inf_eq_right.mpr
      (show V ≤ B from inf_le_right)] at h
  obtain ⟨t,ht⟩ := hfg
  choose enc he using (row_surjective (I := I) (J := Unit))
  refine ⟨t.toList.map enc, fun x => ?_⟩
  have eq : row '' {z | z ∈ t.toList.map enc} = (t : Set (Row I Unit)) := by
    ext z; simp [he]
  rw [sp,eq,ht]
  constructor
  · rintro ⟨hx,hv⟩
    exact ⟨(window_span s i _ x).mpr ⟨d,hx⟩,hv⟩
  · rintro ⟨hx,hv⟩
    obtain ⟨n,he⟩ := (window_span s i _ x).mp hx
    exact ⟨reduce_tail T A (shift_inj s i) W hdj k hA d hd n ⟨he,hB hv⟩,hv⟩

private def closedCheck (i : I) (L : List (Scalar I)) (d : ℕ) :=
  overlap (many (raise i) (d+1) L)
    (many (raise i) (width (oneCode :: L)) ((oneCode :: L).flatten.map (thin i)))
    (many (raise i) d L)

private theorem contract_iff (s : List I) (i : I) (hi : i ∉ s) (L M : List (Scalar I)) :
    contract s i L M ↔ (∀ l ∈ M, row l ∈ sp (i :: s) row L ∧ row l ∈ sp s row [oneCode]) ∧
      ∃ d : ℕ, implies s s (closedCheck i L d) ∧
        implies s s (overlap (many (raise i) d L) [oneCode] M) := by
  let A := sp s row L
  let W := slices i s (oneCode :: L)
  let k := width (oneCode :: L)
  let T : Module.End (scalars s) (Row I Unit) := shift s i
  have fg : W.FG := Submodule.fg_span ((List.finite_toSet _).image _)
  obtain ⟨hA,hB⟩ := low_bounds s i L
  have hdj := slices_disjoint i s hi (oneCode :: L)
  simp only [closedCheck, overlap_iff, row_many]
  constructor
  · intro h
    obtain ⟨d,hd⟩ := tail_stable T A (shift_inj s i) W hdj fg k hA
    refine ⟨fun l hl => (h _).mp (Submodule.subset_span ⟨l,hl,rfl⟩),d,hd,?_⟩
    rintro x ⟨hx,hy⟩
    exact (h x).mpr ⟨(window_span s i _ x).mpr ⟨d,hx⟩,hy⟩
  · rintro ⟨h, d, hd, hl⟩ x
    constructor
    · have le : sp s row M ≤ sp s row [oneCode] := by
        apply Submodule.span_le.mpr
        rintro _ ⟨l,hm,rfl⟩; exact (h l hm).2
      have he : (sp s row M).toAddSubgroup ≤ (sp (i :: s) row L).toAddSubgroup := by
        apply generated
        · exact fun j hj => shift_mem _ j (List.mem_cons_of_mem _ hj) _
        · rintro _ ⟨l,hm,rfl⟩; exact (h l hm).1
      exact fun hx => ⟨he hx,le hx⟩
    · rintro ⟨hx,hy⟩
      obtain ⟨n,hn⟩ := (window_span s i _ x).mp hx
      exact hl ⟨reduce_tail T A (shift_inj s i) W hdj k hA d hd n ⟨hn,hB hy⟩,hy⟩

section CertifyContract
variable [Finite I] [Primcodable I]

private theorem contract_RE (s : List I) (i : I) (hi : i ∉ s) (hs : s.Nodup) :
    REPred (fun z : List (Scalar I) × List (Scalar I) => contract s i z.1 z.2) := by
  let D := List (Scalar I) × List (Scalar I)
  have h1 := pull (sp_rec (i :: s)) (show Primrec (fun z : D × Scalar I => (z.2,z.1.1)) from
    Primrec.snd.pair (Primrec.fst.comp Primrec.fst))
  have h2 := pull (sp_rec s) (show Primrec (fun z : D × Scalar I => (z.2, [oneCode])) from
    Primrec.snd.pair (Primrec.const _))
  have h3 := MetaMathlibExt.REPred.forall_mem
    (R := fun (z : D) l => row l ∈ sp (i :: s) row z.1 ∧ row l ∈ sp s row [oneCode])
    (MetaMathlibExt.REPred.and h1 h2) Primrec.snd
  have himp := implication_RE (J := Unit) base_RE s hs s (fun _ h => h)
  let f (z : D × ℕ) := closedCheck i z.1.1 z.2
  let g (z : D × ℕ) := overlap (many (raise i) z.2 z.1.1) [oneCode] z.1.2
  have hm := many_rec (raise_rec (J := Unit) i)
  have hl : Primrec (fun z : D × ℕ => oneCode :: z.1.1) :=
    Primrec.list_cons.comp (Primrec.const _) (Primrec.fst.comp Primrec.fst)
  have hf : Primrec f := by
    open Primrec in
      exact overlap_rec (hm.comp (succ.comp snd) (fst.comp fst))
        (hm.comp (width_rec.comp hl) (list_map (list_flatten.comp hl)
          ((thin_rec i).comp₂ Primrec₂.right))) (hm.comp snd (fst.comp fst))
  have hg : Primrec g := by
    open Primrec in exact overlap_rec (hm.comp snd (fst.comp fst)) (const [oneCode]) (snd.comp fst)
  have h4 := MetaMathlibExt.REPred.and (pull himp hf) (pull himp hg)
  have h5 := MetaMathlibExt.REPred.exists (R := fun (z : D) d =>
    implies s s (f (z,d)) ∧ implies s s (g (z,d))) h4
  exact (MetaMathlibExt.REPred.and h3 h5).of_eq fun z => (contract_iff s i hi z.1 z.2).symm

private def restriction (s t : List I) (L M : List (Scalar I)) :=
  ∀ x, x ∈ sp s row M ↔ x ∈ sp (t ++ s) row L ∧ x ∈ sp s row [oneCode]

private theorem sp_mono (s t : List I) (h : ∀ a ∈ s, a ∈ t) (L : List (Scalar I)) :
    (sp s row L).toAddSubgroup ≤ (sp t row L).toAddSubgroup := by
  apply generated
  · exact fun j hj => shift_mem t j (h j hj) _
  · exact fun _ hz => Submodule.subset_span hz

private theorem restriction_exists (s t : List I) (ht : (t ++ s).Nodup) (L : List (Scalar I)) :
    ∃ M, restriction s t L M := by
  induction t generalizing L with
  | nil =>
    let V := sp s row L ⊓ sp s row [oneCode]
    have hfin : (sp s row [oneCode] : Submodule (scalars s) (Row I Unit)).FG :=
      Submodule.fg_span ((List.finite_toSet _).image _)
    let B : Submodule (scalars s) (Row I Unit) := sp s row [oneCode]
    have hn := isNoetherian_of_fg_of_noetherian B hfin
    have hfg := (IsNoetherian.noetherian (V.comap B.subtype)).map B.subtype
    rw [Submodule.map_comap_eq,Submodule.range_subtype,inf_eq_right.mpr
      (show V ≤ B from inf_le_right)] at hfg
    obtain ⟨t,ht⟩ := hfg
    choose enc he using (row_surjective (I := I) (J := Unit))
    refine ⟨t.toList.map enc, fun x => ?_⟩
    have eq : row '' {z | z ∈ t.toList.map enc} = (t : Set (Row I Unit)) := by
      ext z; simp [he]
    rw [sp,eq,ht]
    exact Iff.rfl
  | cons i t ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp ht
    obtain ⟨N,hN⟩ := contract_exists (t++s) i hi L
    obtain ⟨M,hM⟩ := ih ht N
    refine ⟨M,fun x => ?_⟩
    rw [hM x,hN x,List.cons_append]
    have h : x ∈ sp s row [oneCode] → x ∈ sp (t ++ s) row [oneCode] :=
      fun hx => sp_mono s (t++s) (fun _ h => List.mem_append_right t h) _ hx
    tauto

/-- For a finite, primitively codable variable type and `t ++ s` without duplicates,
`restriction s t` on pairs of lists of polynomial codes is recursively enumerable. -/
private theorem restriction_RE (s t : List I) (ht : (t ++ s).Nodup) :
    REPred (fun z : List (Scalar I) × List (Scalar I) => restriction s t z.1 z.2) := by
  let D := List (Scalar I) × List (Scalar I)
  induction t with
  | nil =>
    have h1 := pull (sp_rec s) (show Primrec (fun z : D × Scalar I => (z.2,z.1.1)) from
      Primrec.snd.pair (Primrec.fst.comp Primrec.fst))
    have h2 := pull (sp_rec s) (show Primrec (fun z : D × Scalar I => (z.2, [oneCode])) from
      Primrec.snd.pair (Primrec.const _))
    have h3 := MetaMathlibExt.REPred.forall_mem
      (R := fun (z : D) l => row l ∈ sp s row z.1 ∧ row l ∈ sp s row [oneCode])
      (MetaMathlibExt.REPred.and h1 h2) Primrec.snd
    have himp := implication_RE (J := Unit) base_RE s ht s (fun _ h => h)
    have h4 := pull himp (show Primrec (fun z : D => overlap z.1 [oneCode] z.2) from
      overlap_rec Primrec.fst (Primrec.const _) Primrec.snd)
    refine (MetaMathlibExt.REPred.and h3 h4).of_eq fun z => ?_
    rw [overlap_iff]
    constructor
    · rintro ⟨a,b⟩ x
      have le : sp s row z.2 ≤ sp s row z.1 ⊓ sp s row [oneCode] := by
        apply Submodule.span_le.mpr
        rintro _ ⟨l,hl,rfl⟩
        exact a l hl
      exact ⟨fun hx => le hx,fun hx => b hx⟩
    · exact fun h => ⟨fun l hl => (h _).mp (Submodule.subset_span ⟨l,hl,rfl⟩),
        fun x hx => (h x).mpr hx⟩
  | cons i t ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp ht
    have h1 := pull (contract_RE (t++s) i hi ht)
      (show Primrec (fun z : D × List (Scalar I) => (z.1.1,z.2)) from
        (Primrec.fst.comp Primrec.fst).pair Primrec.snd)
    have h2 := pull (ih ht) (show Primrec (fun z : D × List (Scalar I) => (z.2,z.1.2)) from
      Primrec.snd.pair (Primrec.snd.comp Primrec.fst))
    have H := MetaMathlibExt.REPred.exists (R := fun (z : D) N =>
      contract (t++s) i z.1 N ∧ restriction s t N z.2) (MetaMathlibExt.REPred.and h1 h2)
    refine H.of_eq fun z => ?_
    have eq (N) (h : contract (t++s) i z.1 N) : restriction s t N z.2 ↔
        restriction s (i::t) z.1 z.2 := by
      refine forall_congr' fun x => ?_
      rw [h x,List.cons_append]
      have sub : x ∈ sp s row [oneCode] → x ∈ sp (t++s) row [oneCode] :=
        fun hx => sp_mono s (t++s) (fun _ h => List.mem_append_right t h) _ hx
      tauto
    constructor
    · rintro ⟨N,h,h'⟩; exact (eq N h).mp h'
    · intro h'
      obtain ⟨N,h⟩ := contract_exists (t++s) i hi z.1
      exact ⟨N,h,(eq N h).mpr h'⟩

private theorem scalar_one : scalar (oneCode (I := I)) = 1 := by simp [scalar,oneCode,row,mono]

private theorem coord_span (s : List I) (z : Row I Unit) :
    z ∈ sp s row [oneCode] ↔ z () ∈ scalars s := by
  have e : row (oneCode (I := I)) () = 1 := scalar_one
  unfold sp
  have hs : row '' {a : Scalar I | a ∈ [oneCode]} = {row (oneCode (I := I))} := by ext; simp
  rw [hs, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨p,rfl⟩
    change (p : Pol I) * row oneCode () ∈ scalars s
    rw [e,mul_one]
    exact p.property
  · intro hx
    refine ⟨⟨z (),hx⟩,?_⟩
    ext : 1
    change z () * row oneCode () = z ()
    rw [e,mul_one]

private def projectAway (s : List I) : Pol I →+* Pol I :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j => if j ∈ s then MvPolynomial.X j else 0)

private theorem project_mem (s : List I) (a : Pol I) : projectAway s a ∈ scalars s := by
  induction a using MvPolynomial.induction_on with
  | C n =>
    have e : (MvPolynomial.C n : Pol I) = (n : Pol I) := by
      simpa only [Int.cast_id] using map_intCast (MvPolynomial.C : ℤ →+* Pol I) n
    rw [e,map_intCast]
    simpa using (scalars s).toAddSubgroup.zsmul_mem (scalars s).one_mem n
  | add _ _ hx hy => rw [map_add]; exact (scalars s).add_mem hx hy
  | mul_X p i h =>
    rw [map_mul]
    apply (scalars s).mul_mem h
    by_cases hi : i ∈ s
    · simpa [projectAway,hi] using (show (MvPolynomial.X i : Pol I) ∈ scalars s from
        Subring.subset_closure ⟨i,hi,rfl⟩)
    · simp [projectAway,hi]

private theorem project_fix (s : List I) (a : Pol I) (ha : a ∈ scalars s)
    : projectAway s a = a := by
  induction ha using Subring.closure_induction with
  | mem a ha =>
    obtain ⟨i,hi,rfl⟩ := ha
    change i ∈ s at hi
    simp [projectAway,hi]
  | zero => exact map_zero _
  | one => exact map_one _
  | add _ _ _ _ a b => rw [map_add,a,b]
  | mul _ _ _ _ a b => rw [map_mul,a,b]
  | neg _ _ a => rw [map_neg,a]

private theorem contract_full (s : List I) (M : List (Scalar I))
    (hM : sp s row M ≤ sp s row [oneCode]) (a : Pol I) (ha : a ∈ scalars s) :
    a ∈ ideal M ↔ ∃ z ∈ sp s row M, z () = a := by
  constructor
  · intro h
    suffices ∃ z ∈ sp s row M, z () = projectAway s a by rwa [project_fix s a ha] at this
    change a ∈ Submodule.span (Pol I) (scalar '' {l | l ∈ M}) at h
    clear ha
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l,hl,rfl⟩ := hx
      have hm : row l ∈ sp s row M := Submodule.subset_span ⟨l,hl,rfl⟩
      exact ⟨_,hm,(project_fix s _ ((coord_span s _).mp (hM hm))).symm⟩
    | zero => exact ⟨0,Submodule.zero_mem _,by simp⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨x,hx,ex⟩ := hx
      obtain ⟨y,hy,ey⟩ := hy
      exact ⟨x+y,Submodule.add_mem _ hx hy,by rw [Finsupp.add_apply,ex,ey,map_add]⟩
    | smul r _ _ hx =>
      obtain ⟨x,hx,ex⟩ := hx
      let p : scalars s := ⟨projectAway s r,project_mem _ _⟩
      refine ⟨p • x,Submodule.smul_mem _ _ hx,?_⟩
      change projectAway s r * x () = _
      rw [ex,smul_eq_mul,map_mul]
  · rintro ⟨z,hz,rfl⟩
    clear ha
    change z ∈ Submodule.span (scalars s) (row '' {l | l ∈ M}) at hz
    induction hz using Submodule.span_induction with
    | mem _ hz =>
      obtain ⟨l,hl,rfl⟩ := hz
      exact Ideal.subset_span ⟨l,hl,rfl⟩
    | zero => exact Ideal.zero_mem _
    | add _ _ _ _ h k => exact Ideal.add_mem _ h k
    | smul r _ _ h => exact Ideal.mul_mem_left _ (r : Pol I) h

private theorem restrict_ideal (s t : List I) (ht : ∀ i, i ∈ t ++ s) (L M : List (Scalar I))
    (h : restriction s t L M) (a : Pol I) (ha : a ∈ scalars s) :
    a ∈ ideal M ↔ a ∈ ideal L := by
  have hM : sp s row M ≤ sp s row [oneCode] := fun _ hx => ((h _).mp hx).2
  have all (p : Pol I) : p ∈ scalars (t++s) := by
    induction p using MvPolynomial.induction_on with
    | C n =>
      have e : (MvPolynomial.C n : Pol I) = (n : Pol I) := by
        simpa only [Int.cast_id] using map_intCast (MvPolynomial.C : ℤ →+* Pol I) n
      rw [e]; simpa using (scalars (t++s)).toAddSubgroup.zsmul_mem (scalars (t++s)).one_mem n
    | add _ _ h k => exact (scalars _).add_mem h k
    | mul_X _ i h => exact (scalars _).mul_mem h (Subring.subset_closure ⟨i,ht i,rfl⟩)
  have hb := all a
  have hL : sp (t++s) row L ≤ sp (t++s) row [oneCode] :=
    fun x _ => (coord_span _ x).mpr (all _)
  rw [contract_full s M hM _ ha,contract_full (t++s) L hL _ hb]
  refine exists_congr fun z => ?_
  rw [h,coord_span]
  exact ⟨fun ⟨⟨u,v⟩,e⟩ => ⟨u,e⟩,fun ⟨u,e⟩ => ⟨⟨u,e.symm ▸ ha⟩,e⟩⟩

private theorem scalar_mem (l : List (Scalar I)) (p : Scalar I) :
    scalar p ∈ ideal l ↔ row p ∈ Submodule.span (Pol I) (row '' {a | a ∈ l}) := by
  let F : Row I Unit →ₗ[Pol I] Pol I := Finsupp.lapply ()
  have hi : Function.Injective F := by
    intro x y h
    ext : 1
    exact h
  have he : ideal l = Submodule.map F (Submodule.span (Pol I) (row '' {a | a ∈ l})) := by
    rw [Submodule.map_span,Set.image_image]
    rfl
  rw [he]
  exact ⟨fun ⟨x,hx,ex⟩ => (hi (show F x = F (row p) from ex)) ▸ hx,
    fun h => ⟨_,h,rfl⟩⟩

private def varCode (i : I) : Scalar I := [([i],(),true)]

private theorem scalar_var (i : I) : scalar (varCode i) = MvPolynomial.X i := by
  simp [varCode,scalar,row,mono]

private theorem variable_unit (i : I) (M : List (Scalar I)) :
    IsUnit (Rank.letter M i) ↔ row oneCode ∈
      Submodule.span (Pol I) (row '' {a | a ∈ varCode i :: M}) := by
  rw [← scalar_mem,scalar_one]
  have hg : ideal (varCode i :: M) = Submodule.span (Pol I) {MvPolynomial.X i} ⊔ ideal M := by
    have he : scalar '' {a | a ∈ varCode i :: M} = {MvPolynomial.X i} ∪ scalar '' {a | a ∈ M} := by
      ext z; simp [or_and_right,exists_or,scalar_var,eq_comm]
    rw [ideal,he,Ideal.span_union]; rfl
  rw [hg,Submodule.mem_sup, isUnit_iff_exists_inv]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective b
    have h : (1 : Pol I) - a * MvPolynomial.X i ∈ ideal M := by
      apply (Ideal.Quotient.eq_zero_iff_mem).mp
      rw [map_sub,map_one,mul_comm,map_mul]
      exact sub_eq_zero.mpr hb.symm
    exact ⟨_,Submodule.mem_span_singleton.mpr ⟨a,rfl⟩,_,h,by simp⟩
  · rintro ⟨u,hu,v,hv,e⟩
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
    refine ⟨Ideal.Quotient.mk (ideal M) a,?_⟩
    have ev := (Ideal.Quotient.eq_zero_iff_mem).mpr hv
    have he := congrArg (Ideal.Quotient.mk (ideal M)) e
    rw [map_add,ev,add_zero,map_one,smul_eq_mul,mul_comm,map_mul] at he
    exact he

private def unitIn (s : List I) (i : I) (L : List (Scalar I)) :=
  ∃ a ∈ scalars s, a * MvPolynomial.X i - 1 ∈ ideal L

private theorem unitIn_iff (s t : List I) (ht : ∀ i, i ∈ t ++ s) (i : I) (hi : i ∈ s)
    (L M : List (Scalar I)) (h : restriction s t L M) :
    unitIn s i L ↔ IsUnit (Rank.letter M i) := by
  let X : Pol I := MvPolynomial.X i
  have hx : X ∈ scalars s := Subring.subset_closure ⟨i,hi,rfl⟩
  have hfix (a : Pol I) (ha : a ∈ ideal M) : projectAway s a ∈ ideal M := by
    change a ∈ Submodule.span (Pol I) (scalar '' {l | l ∈ M}) at ha
    induction ha using Submodule.span_induction with
    | mem _ ha =>
      obtain ⟨l,hl,rfl⟩ := ha
      have he : scalar l ∈ scalars s := (coord_span _ _).mp
        (((h _).mp (Submodule.subset_span ⟨l,hl,rfl⟩)).2)
      rw [project_fix _ _ he]
      exact Ideal.subset_span ⟨l,hl,rfl⟩
    | zero => simp
    | add _ _ _ _ e f => rw [map_add]; exact Ideal.add_mem _ e f
    | smul a _ _ e => rw [smul_eq_mul,map_mul]; exact Ideal.mul_mem_left _ _ e
  have e (a : Pol I) (ha : a ∈ scalars s) : a * X - 1 ∈ ideal M ↔ a * X - 1 ∈ ideal L :=
    restrict_ideal s t ht L M h _ ((scalars s).sub_mem ((scalars s).mul_mem ha hx)
        (scalars s).one_mem)
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨a,ha,eq⟩
    refine ⟨Ideal.Quotient.mk (ideal M) a,?_⟩
    have he := (Ideal.Quotient.eq_zero_iff_mem).mpr ((e a ha).mpr eq)
    rw [map_sub,map_one,mul_comm,map_mul,sub_eq_zero] at he
    exact he
  · rintro ⟨b,hb⟩
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective b
    have hm : a * X - 1 ∈ ideal M := by
      apply (Ideal.Quotient.eq_zero_iff_mem).mp
      rw [map_sub,map_one,mul_comm,map_mul,sub_eq_zero]; exact hb
    have hp := hfix _ hm
    rw [map_sub,map_mul,project_fix s X hx,map_one] at hp
    exact ⟨_,project_mem s a,(e _ (project_mem s a)).mp hp⟩

private theorem nonunitIn_RE (s : List I) (hs : s.Nodup) (i : I) (hi : i ∈ s) :
    REPred (fun L => ¬ unitIn s i L) := by
  let _ := Fintype.ofFinite I
  let t := (Finset.univ \ s.toFinset).toList
  have ht : (t ++ s).Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _,hs,?_⟩
    intro j hj b hb e
    have hn : j ∉ s := by simpa [t] using hj
    exact hn (e.symm ▸ hb)
  have hall (j : I) : j ∈ t ++ s := by by_cases e : j ∈ s <;> simp [t,e]
  have h := restriction_RE s t ht
  let f (z : List (Scalar I) × List (Scalar I)) : Scalar I × List (Scalar I) :=
    (oneCode, varCode i :: z.2)
  have hf : Primrec f := (Primrec.const _).pair (Primrec.list_cons.comp (Primrec.const _)
      Primrec.snd)
  have hr := MetaMathlibExt.REPred.and h (pull (Detection.negative_mem_RE (I := I) (J := Unit)) hf)
  have hE := MetaMathlibExt.REPred.exists (R := fun L M => restriction s t L M ∧
    row oneCode ∉ Submodule.span (Pol I) (row '' {a | a ∈ varCode i :: M}))
    (hr.of_eq fun _ => Iff.rfl)
  refine hE.of_eq fun L => ?_
  constructor
  · rintro ⟨M,hM,hm⟩; exact mt ((unitIn_iff s t hall i hi L M hM).trans (variable_unit i M)).mp hm
  · intro hn
    obtain ⟨M,hM⟩ := restriction_exists s t ht L
    exact ⟨M,hM,mt ((unitIn_iff s t hall i hi L M hM).trans (variable_unit i M)).mpr hn⟩

end CertifyContract
end Contract

namespace Separation
open Rank

variable {D : Type} [CommRing D]

/-- The element `a` together with the values of `g` and `h` on the list `s`. -/
def generators (s : List I) (a : D) (g h : I → D) : Set D :=
  insert a ((g '' {j | j ∈ s}) ∪ (h '' {j | j ∈ s}))

/-- `a` has no inverse in the subring generated by `a` and the values of `g` and `h` on `s`. -/
def proper (s : List I) (a : D) (g h : I → D) :=
  ¬ ∃ b ∈ Subring.closure (generators s a g h), b * a = 1

private theorem separates (s : List I) (a : D) (g h : I → D) (hu : ∀ j ∈ s, g j * h j = 1)
    (hp : proper s a g h) : infiniteModulo s a g := by
  let R := Subring.closure (generators s a g h)
  have mem (f : I → D) (hf : ∀ i ∈ s, f i ∈ R) (u : List I) (he : inside s u) : ev f u ∈ R := by
    induction u with
    | nil => exact R.one_mem
    | cons i u ih =>
      rw [show ev f (i :: u) = f i * ev f u by simp [ev]]
      exact R.mul_mem (hf i (he i List.mem_cons_self))
        (ih fun j hj => he j (List.mem_cons_of_mem _ hj))
  have inv (v : List I) (hv : inside s v) : ev g v * ev h v = 1 := by
    induction v with
    | nil => simp [ev]
    | cons j v ih =>
      rw [show ev g (j :: v) = g j * ev g v by simp [ev],
        show ev h (j :: v) = h j * ev h v by simp [ev],mul_mul_mul_comm,
        hu j (hv j List.mem_cons_self),one_mul]
      exact ih fun i hi => hv i (List.mem_cons_of_mem _ hi)
  intro u v hu' hv k he
  apply hp
  refine ⟨a^k * ev g u * ev h v,?_,?_⟩
  · apply R.mul_mem
    · exact R.mul_mem (R.pow_mem (Subring.subset_closure (Set.mem_insert _ _)) _)
        (mem g (fun i hi => Subring.subset_closure
          (Set.mem_insert_of_mem _ (Or.inl ⟨i,hi,rfl⟩))) u hu')
    · exact mem h (fun i hi => Subring.subset_closure
        (Set.mem_insert_of_mem _ (Or.inr ⟨i,hi,rfl⟩))) v hv
  · calc
      _ = a^(k+1) * ev g u * ev h v := by rw [pow_succ]; ac_rfl
      _ = 1 := by rw [he,inv v hv]

private abbrev Tags (I : Type) := Option (I × Option Bool)

private def original (i : I) : Tags I := some (i,none)

private def raised (p : Scalar I) : Scalar (Tags I) := p.map fun z => (z.1.map original,z.2)

private def links (s : List I) (a : Scalar I) (g h : I → Scalar I) : List (Tags I × Scalar I) :=
  (none,a) :: s.flatMap (fun j => [(some (j,some true),g j),(some (j,some false),h j)])

private def graph (L : List (Scalar I)) (xs : List (Tags I × Scalar I)) : List (Scalar (Tags I)) :=
  L.map raised ++ xs.map (fun z => varCode z.1 ++ negRow (raised z.2))

private def labels (s : List I) : List (Tags I) :=
  none :: s.flatMap (fun j => [some (j,some true),some (j,some false)])

private theorem labels_nodup (s : List I) : (labels s).dedup.Nodup := List.nodup_dedup _

private theorem labels_mem (s : List I) : (none : Tags I) ∈ (labels s).dedup := by simp [labels]

private def embedding : Pol I →+* Pol (Tags I) := (MvPolynomial.rename original).toRingHom

private theorem scalar_raised (p : Scalar I) : scalar (raised p) = embedding (scalar p) := by
  have e (w : List I) : embedding (mono w) = mono (w.map original) := by
    induction w with
    | nil => simp [mono]
    | cons j w ih =>
      rw [show mono (j :: w) = MvPolynomial.X j * mono w by simp [mono],map_mul,ih]
      simp [embedding,mono]
  induction p with
  | nil => simp [raised,scalar]
  | cons z l ih =>
    obtain ⟨w,⟨⟩,b⟩ := z
    change scalar ((w.map original,(),b) :: raised l) = _
    unfold scalar at *
    rw [row_cons,row_cons,Finsupp.add_apply,Finsupp.add_apply,map_add embedding,ih]
    cases b <;> simp [e]

variable [Finite I] [Primcodable I]

private theorem graph_rel (L : List (Scalar I)) (xs : List (Tags I × Scalar I))
    (i : Tags I) (u : Scalar I) (h : (i,u) ∈ xs) :
    letter (graph L xs) i = Ideal.Quotient.mk (ideal (graph L xs)) (embedding (scalar u)) := by
  have hm : scalar (varCode i ++ negRow (raised u)) ∈ ideal (graph L xs) := by
    exact Ideal.subset_span ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨(i,u),h,rfl⟩),rfl⟩
  have eq : scalar (varCode i ++ negRow (raised u)) = MvPolynomial.X i - embedding (scalar u) := by
    change row _ () = _
    rw [row_add,row_neg,Finsupp.add_apply,Finsupp.neg_apply, ← sub_eq_add_neg]
    exact congrArg₂ (· - ·) (scalar_var i) (scalar_raised u)
  rw [eq] at hm
  exact Ideal.Quotient.eq.mpr hm

private theorem graph_hom (L : List (Scalar I)) (xs : List (Tags I × Scalar I)) :
    ∃ F : AlgebraQ L →+* AlgebraQ (graph L xs), ∀ p : Pol I,
      F (Ideal.Quotient.mk (ideal L) p) = Ideal.Quotient.mk (ideal (graph L xs)) (embedding p) := by
  let q := Ideal.Quotient.mk (ideal (graph L xs))
  have h : ideal L ≤ RingHom.ker (q.comp embedding) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    apply RingHom.mem_ker.mpr
    rw [RingHom.comp_apply,← scalar_raised]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr
      (Ideal.subset_span ⟨_,List.mem_append_left _ (List.mem_map_of_mem hu),rfl⟩)
  exact ⟨Ideal.Quotient.lift (ideal L) (q.comp embedding) (fun x hx => h hx),fun _ => rfl⟩

private theorem specialize_graph (s : List I) (L : List (Scalar I)) (a : Scalar I)
    (g h : I → Scalar I) :
    let B := graph L (links s a g h)
    ∃ F : AlgebraQ B →+* AlgebraQ L,
      F (letter B none) = Ideal.Quotient.mk (ideal L) (scalar a) ∧
      (∀ i, F (letter B (some (i,some true))) = Ideal.Quotient.mk (ideal L) (scalar (g i))) ∧
      (∀ i, F (letter B (some (i,some false))) = Ideal.Quotient.mk (ideal L) (scalar (h i))) := by
  let v : Tags I → Pol I := fun z => match z with
    | none => scalar a
    | some (i,none) => MvPolynomial.X i
    | some (i,some true) => scalar (g i)
    | some (i,some false) => scalar (h i)
  let e : Pol (Tags I) →+* Pol I := MvPolynomial.eval₂Hom MvPolynomial.C v
  have he : e.comp embedding = RingHom.id (Pol I) := by ext i <;> simp [embedding,e,original,v]
  have er (p : Scalar I) : e (scalar (raised p)) = scalar p := by
    rw [scalar_raised,← RingHom.comp_apply,he]; rfl
  have hl (z : Tags I × Scalar I) (hz : z ∈ links s a g h) : v z.1 = scalar z.2 := by
    rcases List.mem_cons.mp hz with rfl | hz
    · rfl
    obtain ⟨i,_,hz⟩ := List.mem_flatMap.mp hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> rfl
  let q := Ideal.Quotient.mk (ideal L)
  have le : ideal (graph L (links s a g h)) ≤ RingHom.ker (q.comp e) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨l,hl',rfl⟩
    apply RingHom.mem_ker.mpr
    rw [RingHom.comp_apply]
    rcases List.mem_append.mp hl' with hL | hG
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hL
      rw [er]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨p,hp,rfl⟩)
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hG
      have eq : scalar (varCode z.1 ++ negRow (raised z.2)) =
          MvPolynomial.X z.1 - scalar (raised z.2) := by
        unfold scalar
        rw [row_add,row_neg,Finsupp.add_apply,Finsupp.neg_apply, ← sub_eq_add_neg,← scalar_var]
        rfl
      rw [eq,map_sub,er,show e (MvPolynomial.X z.1) = scalar z.2 by simp [e,hl z hz],sub_self,
          map_zero]
  refine ⟨Ideal.Quotient.lift _ (q.comp e) (fun x hx => le hx),?_,?_,?_⟩ <;>
    simp [letter,e,v,q]

/-- The value in the finitely presented algebra of a polynomial code. -/
def valueOf (L : List (Scalar I)) (u : Scalar I) : AlgebraQ L :=
  Ideal.Quotient.mk (ideal L) (scalar u)

private theorem mapped_unit {U : Type} (S : List U) (i : U) (L : List (Scalar U)) :
    unitIn S i L ↔ ∃ b ∈ (scalars S).map (Ideal.Quotient.mk (ideal L)), b * letter L i = 1 := by
  have e (b : Pol U) : b * MvPolynomial.X i - 1 ∈ ideal L ↔
      Ideal.Quotient.mk (ideal L) b * letter L i = 1 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul,sub_eq_zero]; rfl
  constructor
  · rintro ⟨a,hb,h⟩
    exact ⟨_,⟨a,hb,rfl⟩,(e a).mp h⟩
  · rintro ⟨_,⟨a,hb,rfl⟩,h⟩
    exact ⟨a,hb,(e a).mpr h⟩

private theorem proper_iff (s : List I) (L : List (Scalar I)) (a : Scalar I) (g h : I → Scalar I) :
    proper s (valueOf L a) (valueOf L ∘ g) (valueOf L ∘ h) ↔
      ¬ unitIn (labels s).dedup none (graph L (links s a g h)) := by
  let xs := links s a g h
  let B := graph L xs
  let q := Ideal.Quotient.mk (ideal B)
  let W := (scalars (labels s).dedup).map q
  let D := Subring.closure (generators s (valueOf L a) (valueOf L ∘ g) (valueOf L ∘ h))
  rw [mapped_unit]
  constructor
  · intro hp
    rintro ⟨b,hb,e⟩
    obtain ⟨F,fa,fg,fh⟩ := specialize_graph s L a g h
    have le : scalars (labels s).dedup ≤ D.comap (F.comp q) := by
      apply Subring.closure_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      change F (letter B j) ∈ D
      change j ∈ (labels s).dedup at hj
      rw [List.mem_dedup,labels,List.mem_cons] at hj
      rcases hj with rfl | hj
      · rw [fa]; exact Subring.subset_closure (Set.mem_insert _ _)
      obtain ⟨i,hi,hj⟩ := List.mem_flatMap.mp hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl
      · rw [fg]
        exact Subring.subset_closure (Set.mem_insert_of_mem _ (Or.inl ⟨i,hi,rfl⟩))
      · rw [fh]
        exact Subring.subset_closure (Set.mem_insert_of_mem _ (Or.inr ⟨i,hi,rfl⟩))
    obtain ⟨b,hb,rfl⟩ := hb
    apply hp
    refine ⟨_,le hb,?_⟩
    have he := congrArg F e
    rw [map_mul,fa,map_one] at he
    exact he
  · intro hn
    rintro ⟨b,hb,e⟩
    obtain ⟨F,hF⟩ := graph_hom L xs
    have key (j : Tags I) (u : Scalar I) (hj : (j,u) ∈ xs) : F (valueOf L u) = letter B j := by
      rw [valueOf,hF,graph_rel L xs j u hj]
    have fa : F (valueOf L a) = letter B none := key _ _ List.mem_cons_self
    have mem (j : Tags I) (hj : j ∈ labels s) : letter B j ∈ W :=
      ⟨MvPolynomial.X j,Subring.subset_closure ⟨j,List.mem_dedup.mpr hj,rfl⟩,rfl⟩
    have le : D ≤ W.comap F := by
      apply Subring.closure_le.mpr
      rintro _ (rfl | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
      · change F (valueOf L a) ∈ W
        rw [fa]; exact mem _ List.mem_cons_self
      · change F (valueOf L (g i)) ∈ W
        rw [key (some (i,some true)) _ (List.mem_cons_of_mem _
          (List.mem_flatMap.mpr ⟨i,hi,List.mem_cons_self⟩))]
        exact mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,hi,List.mem_cons_self⟩))
      · change F (valueOf L (h i)) ∈ W
        rw [key (some (i,some false)) _ (List.mem_cons_of_mem _
          (List.mem_flatMap.mpr ⟨i,hi,by simp⟩))]
        exact mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,hi,by simp⟩))
    exact hn ⟨F b,le hb,by rw [← fa,← map_mul,e,map_one]⟩

private theorem raised_rec : Primrec (raised (I := I)) := by
  open Primrec in
    exact list_map .id (to₂ ((list_map (fst.comp snd) ((dom_finite original).comp₂
      Primrec₂.right)).pair (snd.comp snd)))

private theorem graph_rec : Primrec₂ (graph (I := I)) := by
  open Primrec in
    exact (list_append.comp (list_map fst (raised_rec.comp₂ Primrec₂.right))
      (list_map snd (to₂ (list_append.comp ((dom_finite varCode).comp (fst.comp snd))
        (neg_rec.comp (raised_rec.comp (snd.comp snd))))))).to₂

/-- Polynomial codes assigned to the variables, as an association list. -/
abbrev Assignment (I : Type) := List (I × Scalar I)

/-- Looking up the code assigned to a variable is primitive recursive. -/
theorem at_rec : Primrec₂ (codeAt (I := I)) := by
  open Primrec in exact (option_getD.comp (listLookup.comp snd fst) (const [])).to₂

private abbrev Raw (I : Type) := List (Scalar I) × Scalar I × Assignment I × Assignment I

private def linkData (s : List I) (z : Raw I) := links s z.2.1 (codeAt z.2.2.1) (codeAt z.2.2.2)

private theorem link_rec (s : List I) : Primrec (linkData s) := by
  open Primrec in
    exact list_cons.comp ((const none).pair (fst.comp snd))
      (list_flatMap (const s) (to₂ (list_cons.comp
        (((dom_finite (fun i : I => some (i,some true))).comp snd).pair
          (at_rec.comp (fst.comp (snd.comp (snd.comp fst))) snd))
        (list_cons.comp (((dom_finite (fun i : I => some (i,some false))).comp snd).pair
          (at_rec.comp (snd.comp (snd.comp (snd.comp fst))) snd)) (const [])))))

private theorem proper_RE (s : List I) : REPred (fun z : Raw I =>
    proper s (valueOf z.1 z.2.1) (valueOf z.1 ∘ codeAt z.2.2.1)
      (valueOf z.1 ∘ codeAt z.2.2.2)) := by
  have hp := nonunitIn_RE _ (labels_nodup s) none (labels_mem s)
  exact (pull hp (graph_rec.comp Primrec.fst
      (link_rec s))).of_eq fun z => (proper_iff s _ _ _ _).symm

/-- The polynomial code of a product of two polynomial codes. -/
def product (u v : Scalar I) := applyScalar u v
/-- The polynomial code of a power of a polynomial code. -/
def power (u : Scalar I) (k : ℕ) := powerCode (u,oneCode) k

/-- The value of a product code is the product of the values. -/
@[simp] theorem value_product (L : List (Scalar I)) (u v : Scalar I) :
    valueOf L (product u v) = valueOf L u * valueOf L v := by
  unfold valueOf
  rw [← map_mul]
  apply congrArg
  unfold product scalar
  rw [scalar_eval,Finsupp.smul_apply]; rfl

/-- The value of the code of one is one. -/
@[simp] theorem value_one (L : List (Scalar I)) : valueOf L oneCode = 1 := by
  simp [valueOf,scalar_one]

/-- The value of a power code is the power of the value. -/
@[simp] theorem value_power (L : List (Scalar I)) (u : Scalar I) (n : ℕ) :
    valueOf L (power u n) = valueOf L u ^ n := by
  have e : scalar (power u n) = scalar u ^ n := by
    change row _ () = _
    rw [power,power_eval,Finsupp.smul_apply,smul_eq_mul,show row (oneCode (I := I)) ()
        = 1 from scalar_one,
      mul_one]
  simp [valueOf,e]

/-- Powers of polynomial codes are primitive recursive. -/
theorem power_rec' : Primrec₂ (power (I := I)) :=
  (power_rec.comp (Primrec.fst.pair (Primrec.const oneCode)) Primrec.snd).to₂

variable {Z : Type} [Primcodable Z]

/-- For finite, primitively codable `I`, if the relations and both polynomial codes depend
primitive recursively on the input, equality of their values in the quotient is r.e. -/
theorem value_eq_RE {L : Z → List (Scalar I)} {u v : Z → Scalar I}
    (hl : Primrec L) (hu : Primrec u) (hv : Primrec v) :
    REPred (fun z => valueOf (L z) (u z) = valueOf (L z) (v z)) := by
  let f (z : Z) := (u z ++ negRow (v z), L z)
  have hf : Primrec f := (Primrec.list_append.comp hu (neg_rec.comp hv)).pair hl
  refine (pull (mem_RE (⊥ : Submodule (Pol I) (Row I Unit)) Submodule.fg_bot) hf).of_eq fun z => ?_
  unfold f valueOf
  rw [Ideal.Quotient.eq,sup_bot_eq,← scalar_mem]
  simp [scalar,sub_eq_add_neg]

private theorem all_RE {l : List I} {P : Z → I → Prop}
    (hp : REPred (fun z : Z × I => P z.1 z.2)) : REPred (fun z => ∀ i ∈ l, P z i) :=
  MetaMathlibExt.REPred.forall_mem (R := P) hp (Primrec.const _)

/-- Every element of the finitely presented algebra is the value of some code. -/
theorem value_onto (L : List (Scalar I)) : Function.Surjective (valueOf L) :=
  (Ideal.Quotient.mk_surjective (I := ideal L)).comp scalar_onto

private theorem value_unit_RE {L : Z → List (Scalar I)} {u : Z → Scalar I}
    (hl : Primrec L) (hu : Primrec u) : REPred (fun z => IsUnit (valueOf (L z) (u z))) := by
  have h : Primrec (fun p : Z × Scalar I => product (u p.1) p.2) :=
    applyScalar_rec.comp (hu.comp Primrec.fst) Primrec.snd
  have he := value_eq_RE (hl.comp Primrec.fst) h (Primrec.const oneCode)
  refine (MetaMathlibExt.REPred.exists (R := fun z r => valueOf (L z) (product (u z) r) =
    valueOf (L z) oneCode) he).of_eq fun z => ?_
  simp only [value_product,value_one,isUnit_iff_exists_inv]
  constructor
  · rintro ⟨a,h⟩; exact ⟨_,h⟩
  · rintro ⟨b,h⟩
    obtain ⟨a,rfl⟩ := value_onto (L z) b
    exact ⟨a,h⟩

/-- For a finite, primitively codable variable type, the predicate that the members on
the fixed list `s` are units is recursively enumerable. -/
theorem member_unit_RE (s : List I) : REPred (fun p : Family I => ∀ i ∈ s,
    IsUnit (member p i)) := by
  exact all_RE (P := fun (p : Family I) i => IsUnit (member p i))
    (value_unit_RE (Primrec.fst.comp Primrec.fst) (at_rec.comp (Primrec.snd.comp Primrec.fst)
        Primrec.snd))

private theorem adjusted_RE {L : Z → List (Scalar I)} {a u v : Z → Scalar I} {k : Z → ℕ}
    (hl : Primrec L) (ha : Primrec a) (hu : Primrec u) (hv : Primrec v) (hk : Primrec k) :
    REPred (fun z => ∃ m n : ℕ, valueOf (L z) (v z) * valueOf (L z) (a z)^m =
      valueOf (L z) (u z) ^ k z * valueOf (L z) (a z)^n) := by
  let f (z : Z × ℕ × ℕ) := product (v z.1) (power (a z.1) z.2.1)
  let g (z : Z × ℕ × ℕ) := product (power (u z.1) (k z.1)) (power (a z.1) z.2.2)
  have hf : Primrec f := by
    open Primrec in exact applyScalar_rec.comp (hv.comp fst) (power_rec'.comp (ha.comp fst)
        (fst.comp snd))
  have hg : Primrec g := by
    open Primrec in
      exact applyScalar_rec.comp (power_rec'.comp (hu.comp fst) (hk.comp fst))
        (power_rec'.comp (ha.comp fst) (snd.comp snd))
  have he := value_eq_RE (hl.comp Primrec.fst) hf hg
  refine (MetaMathlibExt.REPred.exists (R := fun z p => valueOf (L z) (f (z,p)) =
    valueOf (L z) (g (z,p))) he).of_eq fun z => ?_
  simp [f,g]

/-- The data of one elimination step: a pivot code, two assignments and an exponent. -/
abbrev Step (I : Type) := Scalar I × Assignment I × Assignment I × ℕ

/-- Algebraic conditions on a pivot, two assignments and an exponent, to remove the member `i`. -/
def witness (s : List I) (i : I) (p : Family I) (z : Step I) :=
  let a := valueOf p.1 z.1
  let g := valueOf p.1 ∘ codeAt z.2.1
  let h := valueOf p.1 ∘ codeAt z.2.2.1
  (a = member p i ∨ a * member p i = 1) ∧
    changeBy s (member p i) (member p) g (z.2.2.2+1) ∧
    (∀ j ∈ s, g j * h j = 1) ∧ proper s a g h

/-- For finite, primitively codable `I` and fixed `s, i`, pairs of families and elimination
steps satisfying `witness s i` are recursively enumerable. -/
theorem witness_RE (s : List I) (i : I) :
    REPred (fun z : Family I × Step I => witness s i z.1 z.2) := by
  let P := Family I × Step I
  let l (z : P) := z.1.1
  let a (z : P) := z.2.1
  let b (z : P) := codeAt z.1.2 i
  let g (z : P) := z.2.2.1
  let h (z : P) := z.2.2.2.1
  let k (z : P) := z.2.2.2.2+1
  have hl : Primrec l := Primrec.fst.comp Primrec.fst
  have ha : Primrec a := Primrec.fst.comp Primrec.snd
  have hb : Primrec b := at_rec.comp (Primrec.snd.comp Primrec.fst) (Primrec.const i)
  have hg : Primrec g := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hh : Primrec h := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hk : Primrec k := Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp Primrec.snd)))
  have hab : Primrec (fun z => product (a z) (b z)) := applyScalar_rec.comp ha hb
  have h0 := MetaMathlibExt.REPred.or (value_eq_RE hl ha hb) (value_eq_RE hl hab
      (Primrec.const oneCode))
  let F (z : P × I) := codeAt z.1.1.2 z.2
  let G (z : P × I) := codeAt (g z.1) z.2
  let H (z : P × I) := codeAt (h z.1) z.2
  have hF : Primrec F := at_rec.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have hG : Primrec G := at_rec.comp (hg.comp Primrec.fst) Primrec.snd
  have hH : Primrec H := at_rec.comp (hh.comp Primrec.fst) Primrec.snd
  have h1 := all_RE (l := s) (P := fun (z : P) j => ∃ m n : ℕ,
    valueOf (l z) (G (z,j)) * valueOf (l z) (b z)^m =
    valueOf (l z) (F (z,j)) ^ k z * valueOf (l z) (b z)^n)
    (adjusted_RE (hl.comp Primrec.fst) (hb.comp Primrec.fst) hF hG (hk.comp Primrec.fst))
  have h2 := all_RE (l := s) (P := fun (z : P) j =>
    valueOf (l z) (product (G (z,j)) (H (z,j))) = valueOf (l z) oneCode)
    (value_eq_RE (hl.comp Primrec.fst) (show Primrec (fun z => product (G z) (H z)) from
      applyScalar_rec.comp hG hH) (Primrec.const oneCode))
  have h3 := pull (proper_RE s) (hl.pair (ha.pair (hg.pair hh)))
  refine (MetaMathlibExt.REPred.and h0 (MetaMathlibExt.REPred.and h1
    (MetaMathlibExt.REPred.and h2 h3))).of_eq fun z => ?_
  simp only [value_product,value_one]
  exact Iff.rfl

private theorem inverse_sep {s : List I} {a b : D} {g : I → D} (hab : a * b = 1)
    (hs : infiniteModulo s a g) : infiniteModulo s b g := by
  intro u v hu hv k he
  apply hs v u hv hu k
  rw [← he,← mul_assoc,← mul_pow,hab,one_pow,one_mul]

/-- If `i ∉ s`, the members on `i :: s` are units and `z` witnesses an elimination step,
`good (i :: s) p` is equivalent to `good s` for the adjusted assignment in `z`. -/
theorem good_step {s : List I} {i : I} (hi : i ∉ s) (p : Family I) (z : Step I)
    (hu : ∀ j ∈ i :: s, IsUnit (member p j)) (hw : witness s i p z) :
    good (i::s) p ↔ good s (p.1,z.2.1) := by
  obtain ⟨ha,ht,hg,hp⟩ := hw
  have hsep := separates _ _ _ _ hg hp
  let g := valueOf p.1 ∘ codeAt z.2.1
  have hS : infiniteModulo s (member p i) g := by
    rcases ha with he | he
    · rw [← he]; exact hsep
    · exact inverse_sep he hsep
  have hv : ∀ j ∈ s, IsUnit (g j) := fun j hj => isUnit_iff_exists_inv.mpr ⟨_,hg j hj⟩
  change (_ ∧ distinct (i :: s) (member p)) ↔ ((∀ j ∈ s, IsUnit (g j)) ∧ distinct s g)
  rw [and_iff_right hu, and_iff_right hv, cons_iff i s hi _ hu]
  exact change_iff _ _ _ _ _ (hu i List.mem_cons_self)
    (fun j hj => hu j (List.mem_cons_of_mem _ hj)) hv (Nat.succ_pos _) ht hS

/-- The members on `s` and their inverses are integral over the integers. -/
def integral (s : List I) (p : Family I) := ∀ i ∈ s,
  IsIntegral ℤ (member p i) ∧ ∃ b : AlgebraQ p.1, member p i * b = 1 ∧ IsIntegral ℤ b

namespace Places

open Polynomial

/-- An element of a commutative ring not integral over `ℤ` stays nonintegral over `ℤ`
under some ring map to a field. -/
private theorem field_image {R : Type} [CommRing R] (x : R) (hx : ¬ IsIntegral ℤ x) :
    ∃ (K : Type) (_ : Field K) (f : R →+* K), ¬ IsIntegral ℤ (f x) := by
  let S : Submonoid R :=
    { carrier := {a | ∃ p : Polynomial ℤ, p.Monic ∧ aeval x p = a}
      one_mem' := ⟨1,monic_one,map_one _⟩
      mul_mem' := by
        rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
        exact ⟨p*q,hp.mul hq,map_mul _ _ _⟩ }
  have h : Disjoint ((⊥ : Ideal R) : Set R) (S : Set R) := by
    rw [Set.disjoint_left]
    rintro a ha ⟨p,hp,he⟩
    refine hx ⟨p,hp,?_⟩
    rw [← Polynomial.aeval_def]
    exact he.trans (show a = 0 from ha)
  obtain ⟨P,hP,_,hd⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal R) S h
  let K := FractionRing (R ⧸ P)
  let f := (algebraMap (R ⧸ P) K).comp (Ideal.Quotient.mk P)
  let _ : Algebra ℤ K := Ring.toIntAlgebra K
  refine ⟨K,inferInstance,f,?_⟩
  rintro ⟨p,hp,he⟩
  rw [← Polynomial.aeval_def] at he
  have hmap : (aeval (f x) : Polynomial ℤ →ₐ[ℤ] K) = f.toIntAlgHom.comp (aeval x) := by
    ext; simp
  rw [hmap,AlgHom.comp_apply] at he
  have e : Ideal.Quotient.mk P (aeval x p) = 0 := by
    apply IsFractionRing.injective (R ⧸ P) K
    rw [map_zero]; exact he
  exact Set.disjoint_left.mp hd ((Ideal.Quotient.eq_zero_iff_mem).mp e) ⟨p,hp,rfl⟩

variable {K : Type} [Field K]

/-- Given a map from the finitely presented algebra to a field `K` and a subfield `E`,
there is a map into a finite extension of `E` preserving every value that lay in `E`. -/
private theorem specialize_finite (L : List (Scalar I)) (f : AlgebraQ L →+* K) (E : Subfield K) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra E M) (_ : Module.Finite E M)
      (g : AlgebraQ L →+* M), ∀ x, ∀ y : E, f x = y → g x = algebraMap E M y := by
  let t := Set.range (fun i : I => f (letter L i))
  let A := Algebra.adjoin E t
  have ft : Algebra.FiniteType E A := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  have hf (x : AlgebraQ L) : f x ∈ A := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    induction p using MvPolynomial.induction_on with
    | C n =>
      have e : (MvPolynomial.C n : Pol I) = (n : Pol I) := by
        simpa only [Int.cast_id] using map_intCast (MvPolynomial.C : ℤ →+* Pol I) n
      rw [e,map_intCast,map_intCast]
      simpa using A.toSubring.toAddSubgroup.zsmul_mem A.one_mem n
    | add _ _ h k => rw [map_add,map_add]; exact A.add_mem h k
    | mul_X p i h =>
      rw [map_mul,map_mul]
      exact A.mul_mem h (Algebra.subset_adjoin ⟨i,rfl⟩)
  obtain ⟨m,hm⟩ := Ideal.exists_maximal A
  let _ := Ideal.Quotient.field m
  have hfin := finite_of_finite_type_of_isJacobsonRing E (A ⧸ m)
  let g := (Ideal.Quotient.mk m).comp (f.codRestrict A hf)
  refine ⟨A ⧸ m,inferInstance,inferInstance,hfin,g,?_⟩
  intro x y he
  change Ideal.Quotient.mk m ((f.codRestrict A hf) x) = Ideal.Quotient.mk m (algebraMap E A y)
  exact congrArg _ (Subtype.ext he)

section RankOne
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

/-- Every nonzero valuation value has a positive power equal to an integer power of `a`. -/
def rankOne (v : Valuation K Γ) (a : Γ) :=
  ∀ x, x ≠ 0 → ∃ (k : ℕ) (n : ℤ), 0 < k ∧ v x ^ k = a ^ n

private theorem climb {E : Type} [Field E] [Algebra E K] [Module.Finite E K]
    (v : Valuation K Γ) (a : Γ) (h : rankOne (v.comap (algebraMap E K)) a) : rankOne v a := by
  intro x hx
  obtain ⟨m,y,hm,_,he⟩ := v.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := E) x)
  have hy : y ≠ 0 := by
    rintro rfl
    exact (pow_ne_zero m (show v x ≠ 0 by simp [hx])) (by simpa using he)
  obtain ⟨k,n,hk,e⟩ := h y hy
  exact ⟨m*k,n,Nat.mul_pos hm hk,by rw [pow_mul,he]; exact e⟩

private theorem nat_small (v : Valuation K Γ) (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih (map_one v).le)

private theorem nat_values (v : Valuation K Γ) :
    ∃ a : Γ, a ≠ 0 ∧ ∀ n : ℕ, (n : K) ≠ 0 → ∃ k : ℕ, v (n : K) = a^k := by
  by_cases he : ∃ n : ℕ, (n : K) ≠ 0 ∧ v (n : K) < 1
  · classical
    let p := Nat.find he
    have hp : (p : K) ≠ 0 ∧ v (p : K) < 1 := Nat.find_spec he
    have hp1 : 1 < p := by
      by_contra! h
      interval_cases p <;> simp at hp
    refine ⟨v (p : K),by simp [hp.1],?_⟩
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      by_cases e : v (n : K) < 1
      · have hmod : v ((n % p : ℕ) : K) < 1 := by
          have hc : ((n % p : ℕ) : K) = n - (p : K) * (n / p : ℕ) := by
            rw [eq_sub_iff_add_eq]
            rw [← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div]
          rw [hc]
          apply lt_of_le_of_lt (v.map_sub _ _)
          rw [map_mul]
          exact max_lt e (lt_of_le_of_lt (mul_le_of_le_one_right zero_le
            (nat_small v _)) hp.2)
        have hz : ((n % p : ℕ) : K) = 0 := by
          by_contra h
          exact (Nat.not_le_of_gt (Nat.mod_lt n (by omega : p > 0)))
            (Nat.find_min' he ⟨h,hmod⟩)
        have en : (n : K) = (p : K) * (n / p : ℕ) := by
          have hh : ((n % p : ℕ) : K) + (p : K) * (n / p : ℕ) = n := by
            rw [← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div]
          rw [hz,zero_add] at hh; exact hh.symm
        have hn' : n > 0 := Nat.pos_of_ne_zero (fun e => hn (by simp [e]))
        obtain ⟨k,hk⟩ := ih _ (Nat.div_lt_self hn' hp1)
          (fun h => hn (by rw [en,h,mul_zero]))
        exact ⟨k+1,by rw [en,map_mul,hk,pow_succ']⟩
      · exact ⟨0,by rw [pow_zero]; exact le_antisymm (nat_small _ _) (not_lt.mp e)⟩
  · refine ⟨1,one_ne_zero,fun n hn => ⟨0,?_⟩⟩
    rw [pow_zero]
    exact le_antisymm (nat_small _ _) (le_of_not_gt fun h => he ⟨n,hn,h⟩)

private theorem prime_field (v : Valuation (⊥ : Subfield K) Γ) :
    ∃ a : Γ, a ≠ 0 ∧ rankOne v a := by
  obtain ⟨a,ha,h⟩ := nat_values v
  let P := (⊥ : Subfield K)
  have hv (z : Subring.closure (∅ : Set K)) (hz : (z : K) ≠ 0) :
      ∃ n : ℕ, v (⟨z,show (z : K) ∈ P from (Subring.closure_le.mpr
        (Set.empty_subset (P.toSubring : Set K))) z.property⟩ : P) = a ^ n := by
    have le : Subring.closure (∅ : Set K) ≤ (Int.castRingHom K).range :=
      Subring.closure_le.mpr (Set.empty_subset _)
    obtain ⟨m,hm⟩ := le z.property
    have eq : (⟨z,show (z : K) ∈ P from (Subring.closure_le.mpr
        (Set.empty_subset (P.toSubring : Set K))) z.property⟩ : P) = (m : P) := by
      apply Subtype.ext
      simpa using hm.symm
    rw [eq]
    have hne : (m : P) ≠ 0 := by
      intro hh
      exact hz (by simpa using congrArg Subtype.val (eq.trans hh))
    cases m with
    | ofNat n => simpa using h n (by simpa using hne)
    | negSucc n =>
      have he : ((Int.negSucc n : ℤ) : P) = -((n+1 : ℕ) : P) := by simp
      rw [he,v.map_neg]; rw [he,neg_ne_zero] at hne
      exact h _ hne
  refine ⟨a,ha,?_⟩
  intro x hx
  have h0 : (x : K) ≠ 0 := fun e => hx (Subtype.ext e)
  have hc : (x : K) ∈ Subfield.closure (∅ : Set K) :=
    (bot_le : (⊥ : Subfield K) ≤ _) x.property
  obtain ⟨u,hu,w,hw,e⟩ := Subfield.mem_closure_iff.mp hc
  have hu0 : u ≠ 0 := fun h => h0 (by rw [← e,h,zero_div])
  have hw0 : w ≠ 0 := fun h => h0 (by rw [← e,h,div_zero])
  obtain ⟨n,hn⟩ := hv ⟨u,hu⟩ hu0
  obtain ⟨m,hm⟩ := hv ⟨w,hw⟩ hw0
  refine ⟨1,(n:ℤ)-m,one_pos,?_⟩
  rw [pow_one,zpow_sub₀ ha,zpow_natCast,zpow_natCast,← hn,← hm,← map_div₀]
  exact congrArg v (Subtype.ext e.symm)

open IntermediateField

private theorem poly_value {F : Type} [Field F] [Algebra F K] (v : Valuation K Γ)
    (h : ∀ a : F, a ≠ 0 → v (algebraMap F K a) = 1) (x : K) (hx : 1 < v x)
    (p : Polynomial F) (hp : p ≠ 0) : v (aeval x p) = v x ^ p.natDegree := by
  have lead : v (p.coeff p.natDegree • x ^ p.natDegree) = v x ^ p.natDegree := by
    rw [Algebra.smul_def,map_mul,map_pow,h _ (by simpa using hp),one_mul]
  rw [aeval_eq_sum_range]
  refine (v.map_sum_eq_of_lt (Finset.self_mem_range_succ _) ?_).trans lead
  intro i hi
  obtain ⟨hi,ne⟩ := Finset.mem_sdiff.mp hi
  have lt : i < p.natDegree := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    (by simpa using ne)
  rw [lead,Algebra.smul_def,map_mul,map_pow]
  by_cases he : p.coeff i = 0
  · rw [he,map_zero,map_zero,zero_mul]
    exact pow_pos (lt_trans zero_lt_one hx) _
  · rw [h _ he,one_mul]
    exact pow_lt_pow_right₀ hx lt

private theorem simple_rank {F : Type} [Field F] [Algebra F K] (x : K)
    (v : Valuation ↥F⟮x⟯ Γ)
    (hF : ∀ a : F, a ≠ 0 → v (algebraMap F F⟮x⟯ a) = 1)
    (hx : 1 < v (⟨x,mem_adjoin_simple_self F x⟩ : F⟮x⟯)) :
    rankOne v (v (⟨x,mem_adjoin_simple_self F x⟩ : F⟮x⟯)) := by
  let y : F⟮x⟯ := ⟨x,mem_adjoin_simple_self F x⟩
  intro b hb
  obtain ⟨p,q,he⟩ := (mem_adjoin_simple_iff F _).mp b.property
  have e : b = aeval y p / aeval y q := by
    apply Subtype.ext
    change (b : K) = F⟮x⟯.val (aeval y p / aeval y q)
    rw [map_div₀,← aeval_algHom_apply,← aeval_algHom_apply]
    exact he
  have hp : p ≠ 0 := by rintro rfl; simp at e; exact hb e
  have hq : q ≠ 0 := by rintro rfl; simp at e; exact hb e
  refine ⟨1,(p.natDegree : ℤ)-q.natDegree,one_pos,?_⟩
  rw [e,pow_one,map_div₀,poly_value v hF y hx p hp,poly_value v hF y hx q hq,
    zpow_sub₀ (ne_of_gt (lt_trans zero_lt_one hx)),zpow_natCast,zpow_natCast]

end RankOne

/-- For a field `K` with an `R`-algebra structure, an element not integral over `R` has
value greater than one for a valuation whose ring contains the image of `R`. -/
private theorem avoiding (R : Type) [CommRing R] [Algebra R K] (x : K) (hx : ¬IsIntegral R x) :
    ∃ V : ValuationSubring K, 1 < V.valuation x ∧ ∀ r : R, algebraMap R K r ∈ V := by
  let A := integralClosure R K
  have hA : IsIntegrallyClosedIn A.toSubring K := by
    rw [Subring.isIntegrallyClosedIn_iff]
    intro z hz
    change IsIntegral R z
    exact isIntegral_trans (A := A) z hz
  obtain ⟨V,hV,hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (show x ∉ A.toSubring from hx)
  exact ⟨V,lt_of_not_ge (fun h => hxV ((V.valuation_le_one_iff _).mp h)),
    fun r => hV (A.algebraMap_mem r)⟩

open IntermediateField

/-- For finite `I`, an element of `AlgebraQ L` not integral over `ℤ` has value above one
after a ring map to a field with a valuation `v` satisfying `rankOne v a` for some nonzero
`a`: every nonzero value has a positive power equal to an integer power of `a`. -/
theorem place (L : List (Scalar I)) (x : AlgebraQ L) (hx : ¬ IsIntegral ℤ x) :
    ∃ (M : Type) (_ : Field M) (g : AlgebraQ L →+* M) (V : ValuationSubring M),
      1 < V.valuation (g x) ∧ ∃ a : V.ValueGroup, a ≠ 0 ∧ rankOne V.valuation a := by
  obtain ⟨K,fieldK,f,hf⟩ := field_image x hx
  let F := (⊥ : Subfield K)
  let E := F⟮f x⟯
  let y : E := ⟨f x,mem_adjoin_simple_self F (f x)⟩
  obtain ⟨M,fieldM,algM,finM,g,hg⟩ := specialize_finite L f E.toSubfield
  have ex : g x = algebraMap E M y := hg x y rfl
  by_cases hi : IsIntegral F (f x)
  · have hE : Module.Finite F E := IntermediateField.adjoin.finiteDimensional hi
    have hm : ¬ IsIntegral ℤ (g x) := by
      rw [ex]
      intro h
      have hy := IsIntegral.tower_bot (R := ℤ) (algebraMap E M).injective h
      exact hf (hy.map E.val.toRingHom.toIntAlgHom)
    obtain ⟨V,hV,_⟩ := avoiding ℤ (g x) hm
    let v := V.valuation.comap (algebraMap E M)
    obtain ⟨a,ha,h⟩ := prime_field (K := K) (v.comap (algebraMap F E))
    exact ⟨M,fieldM,g,V,hV,a,ha,climb (E := E) V.valuation a (climb (E := F) v a h)⟩
  · let _ : Algebra F M := ((algebraMap E M).comp (algebraMap F E)).toAlgebra
    have tower : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hm : ¬ IsIntegral F (g x) := by
      rw [ex]
      intro h
      have hy := IsIntegral.tower_bot (R := F) (algebraMap E M).injective h
      exact hi (hy.map E.val)
    obtain ⟨V,hV,hR⟩ := avoiding F (g x) hm
    let v := V.valuation.comap (algebraMap E M)
    have h1 : 1 < v y := by rw [ex] at hV; exact hV
    refine ⟨M,fieldM,g,V,hV,v y,ne_of_gt (lt_trans zero_lt_one h1),
      climb (E := E) V.valuation _ (simple_rank (F := F) (f x) v ?_ h1)⟩
    intro a ha
    have hle (b : F) : v (algebraMap F E b) ≤ 1 :=
      (V.valuation_le_one_iff _).mpr (hR b)
    apply le_antisymm (hle _)
    have hc := mul_le_of_le_one_right (zero_le : (0 : V.ValueGroup) ≤ v (algebraMap F E a))
      (hle a⁻¹)
    rwa [← map_mul,← map_mul,mul_inv_cancel₀ ha,map_one,map_one] at hc

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

private theorem rank_change (v : Valuation K Γ) (b : Γ) (hb : b ≠ 0) (h : rankOne v b)
    (x : K) (hx : v x ≠ 1) (hx0 : x ≠ 0) : rankOne v (v x) := by
  obtain ⟨k,n,hk,he⟩ := h x hx0
  have hn : n ≠ 0 := by
    rintro rfl
    rw [zpow_zero] at he
    have e : (v x)^((k : ℕ) : ℤ) = 1 := by rw [zpow_natCast,he]
    have := (zpow_eq_one_iff_right₀ zero_le hx).mp e
    omega
  intro y hy
  obtain ⟨d,m,hd,em⟩ := h y hy
  have eq : (v y) ^ ((d : ℤ) * n) = v x ^ ((k : ℤ) * m) := by
    rw [zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,em,he,← zpow_mul,← zpow_mul,mul_comm]
  have hdn : (d : ℤ) * n ≠ 0 := mul_ne_zero (by omega) hn
  by_cases hp : 0 < (d : ℤ)*n
  · refine ⟨((d : ℤ)*n).toNat,k*m,by omega,?_⟩
    rw [← zpow_natCast,Int.toNat_of_nonneg hp.le]; exact eq
  · refine ⟨(-((d : ℤ)*n)).toNat,-((k : ℤ)*m),by omega,?_⟩
    rw [← zpow_natCast,Int.toNat_of_nonneg (by omega),zpow_neg,zpow_neg,eq]

private theorem common_power (v : Valuation K Γ) (c : Γ) (h : rankOne v c)
    (u : I → K) (s : List I) (hu : ∀ i ∈ s, u i ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ ∀ i ∈ s, ∃ n : ℤ, v (u i)^k = c^n := by
  induction s with
  | nil => exact ⟨1,one_pos,by simp⟩
  | cons i s ih =>
    obtain ⟨d,hd,e⟩ := ih fun j hj => hu j (List.mem_cons_of_mem _ hj)
    obtain ⟨m,n,hm,en⟩ := h (u i) (hu i List.mem_cons_self)
    refine ⟨m*d,Nat.mul_pos hm hd,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨n * d,by rw [pow_mul,en,zpow_mul,zpow_natCast]⟩
    · obtain ⟨r,hr⟩ := e j hj
      exact ⟨r * m,by rw [Nat.mul_comm,pow_mul,hr,zpow_mul,zpow_natCast]⟩

private theorem codes (L : List (Scalar I)) (g : I → AlgebraQ L) :
    ∃ l : Assignment I, valueOf L ∘ codeAt l = g := by
  let _ := Fintype.ofFinite I
  choose c hc using (fun i => value_onto L (g i))
  have e (w : List I) (i : I) (hi : i ∈ w) :
      (w.map fun j => (j,c j)).lookup i = some (c i) := by
    induction w with
    | nil => simp at hi
    | cons j w ih =>
      by_cases h : i = j
      · subst j; simp
      · have hb : (i == j) = false := by simpa using h
        rw [List.map_cons,List.lookup]
        simp only [hb]
        exact ih ((List.mem_cons.mp hi).resolve_left h)
  refine ⟨Finset.univ.toList.map (fun j => (j,c j)),funext fun i => ?_⟩
  simp only [Function.comp_apply,codeAt,e (Finset.univ : Finset I).toList i (by simp)]
  exact hc i

/-- A unit not integral in both directions can be paired with its inverse so that the
second element of the pair is not integral over `ℤ`. -/
theorem orient {R : Type} [CommRing R] (x : R) (hu : IsUnit x)
    (h : ¬ (IsIntegral ℤ x ∧ ∃ y : R, x*y=1 ∧ IsIntegral ℤ y)) :
    ∃ a b : R, a*b = 1 ∧ (a = x ∨ a*x = 1) ∧ ¬ IsIntegral ℤ b := by
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hu
  by_cases hx : IsIntegral ℤ x
  · exact ⟨x,y,hy,Or.inl rfl,fun hy' => h ⟨hx,y,hy,hy'⟩⟩
  · have hy' : y*x = 1 := (mul_comm _ _).trans hy
    exact ⟨y,x,hy',Or.inr hy',hx⟩

private theorem adjust {R : Type} [CommRing R] (x y : R) (hx : IsUnit x) (hy : IsUnit y)
    (f : R →+* K) (v : Valuation K Γ) (k : ℕ) (m : ℤ)
    (h : v (f y)^k = v (f x)^m) :
    ∃ c d : R, c*d = 1 ∧ (∃ u w : ℕ, c * x^u = y^k * x^w) ∧ v (f c) = 1 ∧ v (f d) = 1 := by
  have hx0 := (hx.map f).ne_zero
  have hv : v (f x) ≠ 0 := by simp [hx0]
  let u := m.toNat
  let w := (-m).toNat
  have em : m = (u : ℤ) - w := by unfold u w; omega
  have e : v (f y)^k * v (f x)^w = v (f x)^u := by
    rw [em,zpow_sub₀ hv,zpow_natCast,zpow_natCast] at h
    exact (eq_div_iff (pow_ne_zero _ hv)).mp h
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp (hx.pow u)
  let c := y^k * x^w * b
  have ec : c * x^u = y^k * x^w := by
    rw [show c = _ from rfl,mul_assoc,mul_comm b,hb,mul_one]
  have hc : IsUnit c := ((hy.pow k).mul (hx.pow w)).mul
    (isUnit_iff_exists_inv.mpr ⟨_,(mul_comm _ _).trans hb⟩)
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp hc
  have ev : v (f c) = 1 := by
    have eq := congrArg (fun z => v (f z)) ec
    simp only [map_mul,map_pow] at eq
    rw [e] at eq
    exact mul_right_cancel₀ (pow_ne_zero _ hv) (by rwa [one_mul])
  have ed := congrArg (fun z => v (f z)) hd
  simp only [map_mul,map_one,ev,one_mul] at ed
  exact ⟨c,d,hd,⟨u,w,ec⟩,ev,ed⟩

/-- For finite, primitively codable `I`, suppose the members at `i` and on `s` are units.
A ring map to a field with a valuation `v` satisfying `rankOne v c` for some `c ≠ 0` gives
a `witness` step if the image of the member at `i` or of its inverse has value below one. -/
theorem build (p : Family I) (i : I) (s : List I) (hu : IsUnit (member p i))
    (hs : ∀ j ∈ s, IsUnit (member p j)) (a : AlgebraQ p.1)
    (ha : a = member p i ∨ a * member p i = 1)
    (f : AlgebraQ p.1 →+* K) (V : ValuationSubring K) (hl : V.valuation (f a) < 1)
    (c : V.ValueGroup) (hc : c ≠ 0) (hr : rankOne V.valuation c) :
    ∃ z, witness s i p z := by
  let v := V.valuation
  have hne : v (f (member p i)) ≠ 1 := by
    intro h
    rcases ha with rfl | e
    · exact hl.ne h
    · have he := congrArg (fun z => v (f z)) e
      simp only [map_mul,map_one,h,mul_one] at he
      exact hl.ne he
  have h' := rank_change v c hc hr _ hne (hu.map f).ne_zero
  obtain ⟨k,hk,he⟩ := common_power v _ h' (f ∘ member p) s
    (fun j hj => ((hs j hj).map f).ne_zero)
  have ex (j : I) (hj : j ∈ s) : ∃ y z : AlgebraQ p.1, y * z = 1 ∧
      (∃ u w : ℕ, y * member p i ^ u = member p j ^ k * member p i ^ w) ∧
      v (f y) = 1 ∧ v (f z) = 1 := by
    obtain ⟨m,hm⟩ := he j hj
    exact adjust _ _ hu (hs j hj) f v k m hm
  choose! g h hgh using ex
  obtain ⟨u,eu⟩ := value_onto p.1 a
  obtain ⟨G,eG⟩ := codes p.1 g
  obtain ⟨H,eH⟩ := codes p.1 h
  refine ⟨(u,G,H,k-1),?_⟩
  simp only [witness,eu,eG,eH,Nat.sub_add_cancel hk]
  refine ⟨ha,fun j hj => (hgh j hj).2.1, fun j hj => (hgh j hj).1, ?_⟩
  have le : Subring.closure (generators s a g h) ≤ V.toSubring.comap f := by
    apply Subring.closure_le.mpr
    rintro _ (rfl | ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩)
    · exact (V.valuation_le_one_iff _).mp hl.le
    · exact (V.valuation_le_one_iff _).mp (hgh j hj).2.2.1.le
    · exact (V.valuation_le_one_iff _).mp (hgh j hj).2.2.2.le
  rintro ⟨b,hb,eb⟩
  have hle : V.valuation (f b) ≤ 1 := (V.valuation_le_one_iff _).mpr (le hb)
  have e := congrArg (fun z => V.valuation (f z)) eb
  simp only [map_mul,map_one] at e
  exact hl.not_ge (e ▸ mul_le_of_le_one_left zero_le hle)

end Places

end Separation

end Ann

end Eliminate

end ExtraVariable

end OrbitReduction

end

end MathlibExt.GroupTheory.MetabelianConjugacy.Internal
