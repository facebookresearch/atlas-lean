/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.StrongConnectivityAugmentationDefs
public import CSLibExt.Computability.CookLevin
import Mathlib.Data.List.Dedup
import Mathlib.Dynamics.PeriodicPts.Lemmas
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.BoolClosure

/-!
# SAT reduces to strong connectivity augmentation

`satDec_polyManyOneRed_strongConnectivityAugmentation` proves a polynomial-time reduction
from SAT to strong connectivity augmentation via Hamiltonian paths. A new vertex closes the
prescribed path into a cycle. Permitted arcs have weight one, other pairs have weight two,
and the budget equals the number of vertices. Strong connectivity within this budget forces
a single cycle through every vertex.

Finite scans and bounded iterations produce the canonical matrix encoding in polynomial time.
-/

namespace MetaMathlibExt.Complexity.NPComplete.StrongConnectivityAugmentation

private theorem outgoing {n : ℕ} {arcs : List (ℕ × ℕ)} (hn : 2 ≤ n)
    (hc : ∀ u v : Fin n, Relation.ReflTransGen (arcDigraph n arcs).Adj u v)
    (u : ℕ) (hu : u < n) : ∃ v, (u, v) ∈ arcs := by
  by_contra h
  have no : ∀ v : Fin n, ¬ (arcDigraph n arcs).Adj ⟨u, hu⟩ v := by
    intro v hv
    exact h ⟨v, hv⟩
  have fixed (v : Fin n) (hr : Relation.ReflTransGen (arcDigraph n arcs).Adj ⟨u, hu⟩ v) :
      v = ⟨u, hu⟩ := by
    induction hr with
    | refl => rfl
    | tail _ he ih => exact False.elim (no _ (ih ▸ he))
  have h0 := congrArg Fin.val (fixed ⟨0, by omega⟩ (hc _ _))
  have h1 := congrArg Fin.val (fixed ⟨1, by omega⟩ (hc _ _))
  change 0 = u at h0
  change 1 = u at h1
  omega

private theorem vertex_count_le_length {n : ℕ} {arcs : List (ℕ × ℕ)} (hn : 2 ≤ n)
    (hc : ∀ u v : Fin n, Relation.ReflTransGen (arcDigraph n arcs).Adj u v) :
    n ≤ arcs.length := by
  have hsub : List.range n ⊆ arcs.map Prod.fst := by
    intro u hu
    obtain ⟨v, hv⟩ := outgoing hn hc u (List.mem_range.mp hu)
    exact List.mem_map.mpr ⟨(u, v), hv, rfl⟩
  simpa using List.nodup_range.length_le_of_subset hsub

private theorem length_le_cost (w : List (List ℕ)) (arcs : List (ℕ × ℕ))
    (hw : ∀ a ∈ arcs, 0 < weight w a.1 a.2) :
    arcs.length ≤ (arcs.map fun a => weight w a.1 a.2).sum := by
  induction arcs with
  | nil => simp
  | cons a arcs ih =>
    have ha := hw a (by simp)
    have ht := ih (fun b hb => hw b (by simp [hb]))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem budget_lower_bound {i : StrongConnectivityAugmentationInstance}
    (hw : WellFormed i) (hn : 2 ≤ i.1) (he : i.2.1 = [])
    (hf : StrongConnectivityAugmentationFeasible i) : i.1 ≤ i.2.2.2 := by
  obtain ⟨arcs, ha, hb, hc⟩ := hf
  have hconn : ∀ u v : Fin i.1, Relation.ReflTransGen (arcDigraph i.1 arcs).Adj u v := by
    simpa [he] using hc
  have hl := vertex_count_le_length hn hconn
  have hw' := length_le_cost i.2.2.1 arcs (fun a h =>
    hw.2.2.2.1 a.1 (ha a h).1 a.2 (ha a h).2)
  omega

private theorem unit_cost {w : List (List ℕ)} {arcs : List (ℕ × ℕ)}
    (hp : ∀ a ∈ arcs, 0 < weight w a.1 a.2)
    (hb : (arcs.map fun a => weight w a.1 a.2).sum ≤ arcs.length) :
    ∀ a ∈ arcs, weight w a.1 a.2 = 1 := by
  induction arcs with
  | nil => simp
  | cons a arcs ih =>
    have ha := hp a (by simp)
    have ht : ∀ b ∈ arcs, 0 < weight w b.1 b.2 := fun b h => hp b (by simp [h])
    have hl := length_le_cost w arcs ht
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hb
    have he : weight w a.1 a.2 = 1 := by omega
    intro b h
    rcases List.mem_cons.mp h with rfl | h
    · exact he
    · exact ih ht (by omega) b h

private theorem unique_outgoing {n : ℕ} {arcs : List (ℕ × ℕ)} (hn : 2 ≤ n)
    (hc : ∀ u v : Fin n, Relation.ReflTransGen (arcDigraph n arcs).Adj u v)
    (hl : arcs.length ≤ n) {u v z : ℕ} (hv : (u, v) ∈ arcs) (hz : (u, z) ∈ arcs) :
    v = z := by
  have hsub : List.range n ⊆ (arcs.map Prod.fst).dedup := by
    intro a ha
    obtain ⟨b, hb⟩ := outgoing hn hc a (List.mem_range.mp ha)
    exact List.mem_dedup.mpr (List.mem_map.mpr ⟨(a, b), hb, rfl⟩)
  have hd : (arcs.map Prod.fst).Nodup := by
    apply List.nodup_iff_le_length_dedup.mpr
    have h := List.nodup_range.length_le_of_subset hsub
    simp only [List.length_range, List.length_map] at *
    omega
  exact congrArg Prod.snd (List.inj_on_of_nodup_map hd hv hz rfl)

private theorem iterate_of_reachable {α : Type} {r : α → α → Prop} {f : α → α}
    (hf : ∀ a b, r a b → f a = b) {u v : α} (h : Relation.ReflTransGen r u v) :
    ∃ k, f^[k] u = v := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hab ih =>
    obtain ⟨k, rfl⟩ := ih
    exact ⟨k + 1, by rw [Function.iterate_succ_apply', hf _ _ hab]⟩

private theorem period_eq_card {n : ℕ} (f : Fin n → Fin n) (u : Fin n)
    (h : ∀ a b, ∃ k, f^[k] a = b) : Function.minimalPeriod f u = n := by
  obtain ⟨k, hk⟩ := h (f u) u
  have hp : Function.IsPeriodicPt f (k + 1) u := by
    change f^[k + 1] u = u
    rw [Function.iterate_succ_apply, hk]
  have hpos := hp.minimalPeriod_pos (Nat.zero_lt_succ _)
  have hs : Function.Surjective (fun i : Fin (Function.minimalPeriod f u) => f^[i.val] u) := by
    intro v
    obtain ⟨j, hj⟩ := h u v
    refine ⟨⟨j % Function.minimalPeriod f u, Nat.mod_lt _ hpos⟩, ?_⟩
    exact Function.iterate_mod_minimalPeriod_eq.trans hj
  have hle := Fintype.card_le_of_surjective _ hs
  have hge := Function.minimalPeriod_le_card (f := f) (x := u)
  simp only [Fintype.card_fin] at hle hge
  exact Nat.le_antisymm hge hle

private theorem successor_of_tight_budget {i : StrongConnectivityAugmentationInstance}
    (hw : WellFormed i) (hn : 2 ≤ i.1) (he : i.2.1 = []) (hb : i.2.2.2 ≤ i.1)
    (hf : StrongConnectivityAugmentationFeasible i) :
    ∃ f : Fin i.1 → Fin i.1,
      (∀ u : Fin i.1, weight i.2.2.1 u (f u) = 1) ∧
      (∀ u v, ∃ k, f^[k] u = v) ∧
      ∀ u, Function.minimalPeriod f u = i.1 := by
  classical
  obtain ⟨arcs, ha, hcost, hc⟩ := hf
  have hconn : ∀ u v : Fin i.1, Relation.ReflTransGen (arcDigraph i.1 arcs).Adj u v := by
    simpa [he] using hc
  have hpos : ∀ a ∈ arcs, 0 < weight i.2.2.1 a.1 a.2 := fun a h =>
    hw.2.2.2.1 a.1 (ha a h).1 a.2 (ha a h).2
  have hlo := vertex_count_le_length hn hconn
  have hhi := length_le_cost i.2.2.1 arcs hpos
  have hall := unit_cost hpos (by omega)
  have hex (u : Fin i.1) : ∃ v : Fin i.1, (u.val, v.val) ∈ arcs := by
    obtain ⟨v, hv⟩ := outgoing hn hconn u u.isLt
    exact ⟨⟨v, (ha _ hv).2⟩, hv⟩
  choose f hmem using hex
  have hfun (u v : Fin i.1) (h : (arcDigraph i.1 arcs).Adj u v) : f u = v := by
    apply Fin.ext
    exact unique_outgoing hn hconn (by omega) (hmem u) h
  have horbit (u v : Fin i.1) : ∃ k, f^[k] u = v :=
    iterate_of_reachable hfun (hconn u v)
  exact ⟨f, fun u => hall _ (hmem u), horbit, fun u => period_eq_card f u horbit⟩

open Cslib.Complexity.Karp

private def allowed (s t n : ℕ) (es : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  (u = n ∧ v = s) ∨ (u = t ∧ v = n) ∨ (u < n ∧ v < n ∧ (u, v) ∈ es)

private instance instAllowedDecidable (s t n : ℕ) (es : List (ℕ × ℕ)) (u v : ℕ) :
    Decidable (allowed s t n es u v) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private def matrix (s t n : ℕ) (es : List (ℕ × ℕ)) : List (List ℕ) :=
  (List.range (n + 1)).map fun u =>
    (List.range (n + 1)).map fun v => if allowed s t n es u v then 1 else 2

private def fromPath (s t n : ℕ) (es : List (ℕ × ℕ)) :
    StrongConnectivityAugmentationInstance := (n + 1, [], matrix s t n es, n + 1)

private theorem weight_matrix {s t n u v : ℕ} {es : List (ℕ × ℕ)}
    (hu : u < n + 1) (hv : v < n + 1) :
    weight (matrix s t n es) u v = if allowed s t n es u v then 1 else 2 := by
  simp [weight, matrix, List.getD_eq_getElem?_getD, hu, hv]

private theorem fromPath_wellFormed (s t n : ℕ) (es : List (ℕ × ℕ)) :
    WellFormed (fromPath s t n es) := by
  refine ⟨by simp [fromPath], by simp [fromPath, matrix], ?_, ?_, Nat.zero_lt_succ _⟩
  · intro row hr
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hr
    simp [fromPath]
  · intro u hu v hv
    change 0 < weight (matrix s t n es) u v
    rw [weight_matrix hu hv]
    split <;> decide

private theorem path_of_feasible {s t n : ℕ} {es : List (ℕ × ℕ)}
    (hs : s < n) (ht : t < n) (h : StrongConnectivityAugmentationFeasible (fromPath s t n es)) :
    ∃ p, IsHamPath n es s t p := by
  classical
  obtain ⟨f, hw, _, hp⟩ := successor_of_tight_budget (fromPath_wellFormed s t n es)
    (by dsimp [fromPath]; omega) rfl (by rfl) h
  change Fin (n + 1) → Fin (n + 1) at f
  let z : Fin (n + 1) := ⟨n, by omega⟩
  have hf (u : Fin (n + 1)) : allowed s t n es u (f u) := by
    have hh := hw u
    change weight (matrix s t n es) u (f u) = 1 at hh
    rw [weight_matrix u.isLt (f u).isLt] at hh
    split at hh
    · assumption
    · contradiction
  have hperiod : Function.minimalPeriod f z = n + 1 := hp z
  have hne (j : ℕ) (hj : j < n) : (f^[j + 1] z).val < n := by
    have hn : f^[j + 1] z ≠ z := by
      intro he
      have hh := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := z)
        (x₁ := j + 1) (x₂ := 0) (by simp [hperiod]; omega) (by simp [hperiod]) he
      omega
    have hv : (f^[j + 1] z).val < n + 1 := (f^[j + 1] z).isLt
    have he : (f^[j + 1] z).val ≠ n := fun h => hn (Fin.ext h)
    omega
  let p := (List.range n).map fun j => (f^[j + 1] z).val
  refine ⟨p, ?_, by simp [p], ?_, ?_, ?_, ?_⟩
  · apply List.nodup_range.map_on
    intro a ha b hb he
    simp only [List.mem_range] at ha hb
    have hh := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := z)
      (x₁ := a + 1) (x₂ := b + 1) (by simp [hperiod]; omega)
      (by simp [hperiod]; omega) (Fin.ext he)
    omega
  · intro u hu
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
    exact hne j (List.mem_range.mp hj)
  · have hz : (f z).val = s := by
      have hh := hf z
      simp only [allowed, show z.val = n from rfl] at hh
      omega
    have hn : n ≠ 0 := by omega
    simp [p, List.head?_range, hn, hz]
  · have he : f (f^[n] z) = z := by
      rw [← Function.iterate_succ_apply' f n z]
      simpa [hperiod] using Function.iterate_minimalPeriod (f := f) (x := z)
    have hlast : (f^[n] z).val = t := by
      have hh := hf (f^[n] z)
      rw [he] at hh
      have hb : (f^[n] z).val < n := by
        simpa only [show n - 1 + 1 = n by omega] using hne (n - 1) (by omega)
      simp only [allowed, show z.val = n from rfl] at hh
      omega
    have hn : n ≠ 0 := by omega
    simpa only [p, List.getLast?_map, List.getLast?_range, hn, ite_false, Option.map_some,
      show n - 1 + 1 = n by omega] using
      congrArg some hlast
  · rw [List.isChain_map, List.isChain_range]
    intro j hj
    have h₁ := hne j (by omega)
    have h₂ := hne (j + 1) (by omega)
    have hh := hf (f^[j + 1] z)
    rw [← Function.iterate_succ_apply' f (j + 1) z] at hh
    simp only [Nat.succ_eq_add_one] at hh ⊢
    refine ⟨?_, h₁, h₂⟩
    simp only [allowed] at hh
    rcases hh with ⟨he, _⟩ | ⟨_, he⟩ | ⟨_, _, he⟩
    · omega
    · omega
    · exact he

private theorem chain_arcs {α : Type} (r : α → α → Prop) (p : List α) :
    p.IsChain r ↔ ∀ a ∈ p.zip p.tail, r a.1 a.2 := by
  induction p with
  | nil => simp
  | cons a p ih =>
    cases p with
    | nil => simp
    | cons b p => simpa [List.isChain_cons_cons] using and_congr_right (fun _ => ih)

private theorem path_covers {n s t : ℕ} {es : List (ℕ × ℕ)} {p : List ℕ}
    (hp : IsHamPath n es s t p) {v : ℕ} (hv : v < n) : v ∈ p := by
  by_contra hm
  have hd : (v :: p).Nodup := List.nodup_cons.mpr ⟨hm, hp.1⟩
  have hsub : v :: p ⊆ List.range n := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact List.mem_range.mpr hv
    · exact List.mem_range.mpr (hp.2.2.1 u hu)
  have hh := hd.length_le_of_subset hsub
  simp [hp.2.1] at hh

private theorem lift_reachable {n u v : ℕ} {arcs : List (ℕ × ℕ)}
    (ha : ∀ e ∈ arcs, e.1 < n ∧ e.2 < n) (hu : u < n) (hv : v < n)
    (h : Relation.ReflTransGen (fun a b => (a, b) ∈ arcs) u v) :
    Relation.ReflTransGen (arcDigraph n arcs).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction h with
  | refl => exact .refl
  | tail h he ih => exact .tail (ih (ha _ he).1) he

private theorem feasible_of_path {s t n : ℕ} {es : List (ℕ × ℕ)} {p : List ℕ}
    (hs : s < n) (ht : t < n) (hp : IsHamPath n es s t p) :
    StrongConnectivityAugmentationFeasible (fromPath s t n es) := by
  let arcs := (n, s) :: (t, n) :: p.zip p.tail
  have pairs (e : ℕ × ℕ) (he : e ∈ p.zip p.tail) :
      e.1 < n ∧ e.2 < n ∧ e ∈ es := by
    have hh := (chain_arcs _ p).mp hp.2.2.2.2.2 e he
    exact ⟨hh.2.1, hh.2.2, hh.1⟩
  have ha : ∀ e ∈ arcs, e.1 < n + 1 ∧ e.2 < n + 1 := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨by omega, by omega⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨by omega, by omega⟩
    obtain ⟨hu, hv, _⟩ := pairs e he
    exact ⟨by omega, by omega⟩
  have hw : ∀ e ∈ arcs, weight (matrix s t n es) e.1 e.2 = 1 := by
    intro e he
    rw [weight_matrix (ha e he).1 (ha e he).2, ite_eq_left]
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl ⟨rfl, rfl⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (pairs e he))
  have hcost : (arcs.map fun a => weight (matrix s t n es) a.1 a.2).sum = n + 1 := by
    rw [List.map_congr_left hw]
    simp [arcs, hp.2.1]
    omega
  have hc : p.IsChain (fun a b => (a, b) ∈ arcs) := by
    apply (chain_arcs _ p).mpr
    intro e he
    simp [arcs, he]
  have hs' (hne : p ≠ []) : p.head hne = s := by
    have hh := hp.2.2.2.1
    rwa [List.head?_eq_some_head hne, Option.some.injEq] at hh
  have ht' (hne : p ≠ []) : p.getLast hne = t := by
    have hh := hp.2.2.2.2.1
    rwa [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hh
  have hfrom : ∀ u ∈ p, Relation.ReflTransGen (fun a b => (a, b) ∈ arcs) n u :=
    hc.induction _ p (fun {_ _} he hr => hr.tail he) (fun hne => by
      rw [hs' hne]
      exact .single (by simp [arcs]))
  have hto : ∀ u ∈ p, Relation.ReflTransGen (fun a b => (a, b) ∈ arcs) u n :=
    hc.backwards_induction _ p (fun {_ _} he hr => hr.head he) (fun hne => by
      rw [ht' hne]
      exact .single (by simp [arcs]))
  refine ⟨arcs, ha, ?_, ?_⟩
  · exact hcost.le
  · intro u v
    have hu := u.isLt
    have hv := v.isLt
    have huu : u.val = n ∨ u.val < n := by dsimp [fromPath] at hu; omega
    have hvv : v.val = n ∨ v.val < n := by dsimp [fromPath] at hv; omega
    have h₁ : Relation.ReflTransGen (fun a b => (a, b) ∈ arcs) u.val n := by
      rcases huu with he | he
      · rw [he]
      · exact hto _ (path_covers hp he)
    have h₂ : Relation.ReflTransGen (fun a b => (a, b) ∈ arcs) n v.val := by
      rcases hvv with he | he
      · rw [he]
      · exact hfrom _ (path_covers hp he)
    exact lift_reachable ha hu hv (h₁.trans h₂)

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize polyLengthLe)

private def reserve (w acc : Bits) : Bits :=
  delimit acc ++ (delimit w ++ List.replicate (32 * (w.length + 1) ^ 2) false)

private def nextState (f : Bits → Bits) (x : Bits) : Bits :=
  let w := firstFrame (afterFrame x)
  let w' := delimit (firstFrame w) ++ (afterFrame w).tail
  reserve w' (f w' ++ firstFrame x)

private def emitStep (f : Bits → Bits) (x : Bits) : Bits :=
  if (afterFrame (firstFrame (afterFrame x))).isEmpty then x
  else if (nextState f x).length ≤ x.length then nextState f x else x

private theorem reserve_length (w acc : Bits) :
    (reserve w acc).length = 2 * acc.length + 2 * w.length + 2 + 32 * (w.length + 1) ^ 2 := by
  simp [reserve]
  omega

private theorem emitStep_poly {f : Bits → Bits} (hf : IsPolyTime f) : IsPolyTime (emitStep f) := by
  have hw := polyAfterFrame.comp polyFirstFrame
  have ht := (hw.comp polyAfterFrame).comp polyTail
  have hn := polyPack (hw.comp polyFirstFrame) ht
  have hpad := polySize (Polynomial.C 32 * (Polynomial.X + 1) ^ 2)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one] at hpad
  have hnext : IsPolyTime (nextState f) :=
    polyPack (polyAppend (hn.comp hf) polyFirstFrame) (polyPack hn (hn.comp hpad))
  have hempty := (hw.comp polyAfterFrame).comp polyIsEmpty
  convert polyIte hempty ⟨Turing.idComputableInPolyTime bitEncode⟩
    (polyIte ((polyPair ⟨Turing.idComputableInPolyTime bitEncode⟩ hnext).comp polyLengthLe)
      hnext ⟨Turing.idComputableInPolyTime bitEncode⟩) using 1
  funext x
  simp only [emitStep, Function.comp_def, decide_eq_true_eq, id_eq]

private theorem emitStep_run (f : Bits → Bits)
    (hf : ∀ w, (f w).length ≤ 16 * (w.length + 1)) (c acc : Bits) (n k : ℕ)
    (hk : n ≤ k) :
    (emitStep f)^[k] (reserve (delimit c ++ List.replicate n false) acc) =
      reserve (delimit c ++ [])
        ((List.range n).flatMap (fun j => f (delimit c ++ List.replicate j false)) ++ acc) := by
  induction k generalizing n acc with
  | zero =>
    have he : n = 0 := by omega
    simp [he]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases n with
    | zero =>
      have he : emitStep f (reserve (delimit c ++ List.replicate 0 false) acc) =
          reserve (delimit c ++ []) acc := by
        simp only [emitStep, reserve, List.replicate_zero, afterFrame_delimit,
          firstFrame_delimit, List.isEmpty_nil, ite_true]
      rw [he]
      simpa using ih acc 0 (by omega)
    | succ n =>
      have hbound := hf (delimit c ++ List.replicate n false)
      have hlen : (reserve (delimit c ++ List.replicate n false)
          (f (delimit c ++ List.replicate n false) ++ acc)).length ≤
          (reserve (delimit c ++ List.replicate (n + 1) false) acc).length := by
        rw [reserve_length, reserve_length]
        simp only [List.length_append, List.length_replicate] at *
        nlinarith
      have hstep : emitStep f (reserve (delimit c ++ List.replicate (n + 1) false) acc) =
          reserve (delimit c ++ List.replicate n false)
            (f (delimit c ++ List.replicate n false) ++ acc) := by
        simp only [emitStep, nextState, reserve, afterFrame_delimit, firstFrame_delimit,
          List.replicate_succ, List.isEmpty_cons, Bool.false_eq_true, ite_false, List.tail_cons]
        exact ite_eq_left hlen
      rw [hstep, ih _ n (by omega)]
      simp [List.range_succ, List.append_assoc]

private theorem polyFlatRange {f : Bits → ℕ → Bits}
    (hf : IsPolyTime (fun w => f (firstFrame w) (afterFrame w).length))
    (hb : ∀ w : Bits, (f (firstFrame w) (afterFrame w).length).length ≤ 16 * (w.length + 1))
    {c xs : Bits → Bits} (hc : IsPolyTime c) (hx : IsPolyTime xs) :
    IsPolyTime (fun x => (List.range (xs x).length).flatMap (f (c x))) := by
  have hz : IsPolyTime (fun x : Bits => List.replicate x.length false) := by
    simpa using polySize Polynomial.X
  have hw := polyPack hc (hx.comp hz)
  have hpad := polySize (Polynomial.C 32 * (Polynomial.X + 1) ^ 2)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one] at hpad
  have hi : IsPolyTime
      (fun x => reserve (delimit (c x) ++ List.replicate (xs x).length false) []) :=
    polyPack (polyConst []) (polyPack hw (hw.comp hpad))
  have hs := (emitStep_poly hf).iterate 0 (fun w => by
    simp only [length_bitEncode_bits]
    unfold emitStep
    split
    · omega
    · split <;> omega)
  convert (hi.comp hs).comp polyFirstFrame using 2 with x
  simp only [Function.comp_apply]
  rw [emitStep_run _ hb]
  · simp [reserve]
  · simp only [length_bitEncode_bits, reserve_length, List.length_append,
      List.length_replicate, length_delimit, List.length_nil]
    omega

private def frontStep (q b : Bool) : Bool × Bits :=
  (q && b, if q && b then [false] else [])

private def front : Bits → Bits := scan frontStep (fun _ => []) true
private def rest : Bits → Bits :=
  scan (fun q b => (q && b, if q then [] else [b])) (fun _ => []) true

private theorem scan_false (x : Bits) :
    scan frontStep (fun _ => []) false x = [] ∧
      scan (fun q b => (q && b, if q then [] else [b])) (fun _ => []) false x = x := by
  induction x with
  | nil => simp [scan]
  | cons b x ih => simp [scan, frontStep, ih]

private theorem unary_fields (n : ℕ) (x : Bits) :
    front (List.replicate n true ++ false :: x) = List.replicate n false ∧
      rest (List.replicate n true ++ false :: x) = x := by
  induction n with
  | zero => simp [front, rest, scan, frontStep, scan_false]
  | succ n ih => simpa [front, rest, List.replicate_succ, scan, frontStep] using ih

private theorem front_length (x : Bits) : (front x).length ≤ x.length := by
  induction x with
  | nil => simp [front, scan]
  | cons b x ih =>
    cases b <;> simp_all [front, scan, frontStep, scan_false]

private theorem rest_length (x : Bits) : (rest x).length ≤ x.length := by
  induction x with
  | nil => simp [rest, scan]
  | cons b x ih =>
    cases b <;> simp_all [rest, scan, scan_false]
    omega

private def pairStep (q b : Bool) : Bool × Bits :=
  if b then (q, if q then [true, false] else [true, true, true, false])
  else (!q, if q then [false] else [true, false])

private def framedEdges : Bits → Bits := scan pairStep (fun _ => []) false

private theorem pair_frame (u v : ℕ) (x : Bits) :
    framedEdges (List.replicate u true ++ false :: (List.replicate v true ++ false :: x)) =
      delimit (delimit (List.replicate u false) ++ List.replicate v false) ++ framedEdges x := by
  have hv : scan pairStep (fun _ => []) true (List.replicate v true ++ false :: x) =
      delimit (List.replicate v false) ++ framedEdges x := by
    induction v with
    | zero => rfl
    | succ v ih => simpa [List.replicate_succ, scan, pairStep, delimit] using ih
  induction u with
  | zero => simpa [framedEdges, scan, pairStep, delimit] using congrArg ([true, false] ++ ·) hv
  | succ u ih => simpa [framedEdges, List.replicate_succ, scan, pairStep, delimit] using ih

private def unaryPair (e : ℕ × ℕ) : Bits :=
  delimit (List.replicate e.1 false) ++ List.replicate e.2 false

private theorem edges_frames (es : List (ℕ × ℕ)) :
    framedEdges (es.flatMap fun e =>
      List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])) =
      ((es.map unaryPair).map delimit).flatten := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.map_cons, List.flatten_cons]
    rw [List.append_assoc]
    simpa only [List.cons_append, List.append_assoc, List.nil_append, unaryPair] using
      (pair_frame e.1 e.2 _).trans (congrArg (delimit (unaryPair e) ++ ·) ih)

private def pairEqual (c e : Bits) : Bool :=
  decide ((firstFrame c).length = (firstFrame e).length ∧
    (afterFrame c).length = (afterFrame e).length)

private theorem polyLengthEq {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => decide ((a x).length = (b x).length)) := by
  have h := IsPolyTime.combine Bool.and ((polyPair hb ha).comp polyLengthLe)
    ((polyPair ha hb).comp polyLengthLe)
  simpa only [Function.comp_def, ← Bool.decide_and, Nat.le_antisymm_iff] using h

private theorem pairEqual_poly :
    IsPolyTime (fun x => pairEqual (firstFrame x) (afterFrame x)) := by
  have h := IsPolyTime.combine Bool.and
    (polyLengthEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyLengthEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))
  simpa only [pairEqual, ← Bool.decide_and, Function.comp_def] using h

private def edgeHit (x i j : Bits) : Bool :=
  anyF pairEqual (delimit i ++ j) (framedEdges (rest (rest (rest x))))

private theorem edgeHit_encode (s t n i j : ℕ) (es : List (ℕ × ℕ)) :
    edgeHit (Cslib.Complexity.Path.encodeP s t n es)
      (List.replicate i false) (List.replicate j false) = decide ((i, j) ∈ es) := by
  simp only [edgeHit, Cslib.Complexity.Path.encodeP, encodeE, (unary_fields _ _).2,
    edges_frames, anyF, undelimitBlocks_flatten_delimit, List.any_map]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Function.comp_apply, pairEqual, unaryPair,
    firstFrame_delimit, afterFrame_delimit, List.length_replicate, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u, v⟩, he, rfl, rfl⟩
    exact he
  · intro he
    exact ⟨(i, j), he, rfl, rfl⟩

private def vertexCount (x : Bits) : Bits := front (rest (rest x))

private def cellAllowed (x i j : Bits) : Bool :=
  (decide (i.length = (vertexCount x).length) && decide (j.length = (front x).length)) ||
    (decide (i.length = (front (rest x)).length) && decide (j.length = (vertexCount x).length)) ||
    ((decide (i.length < (vertexCount x).length) &&
      decide (j.length < (vertexCount x).length)) && edgeHit x i j)

private theorem cellAllowed_encode (s t n i j : ℕ) (es : List (ℕ × ℕ)) :
    cellAllowed (Cslib.Complexity.Path.encodeP s t n es)
      (List.replicate i false) (List.replicate j false) = decide (allowed s t n es i j) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, cellAllowed, edgeHit_encode]
  simp only [vertexCount, Cslib.Complexity.Path.encodeP, encodeE, (unary_fields _ _).1,
    (unary_fields _ _).2, List.length_replicate, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, allowed, and_assoc, or_assoc]

private theorem cellAllowed_poly {x i j : Bits → Bits}
    (hx : IsPolyTime x) (hi : IsPolyTime i) (hj : IsPolyTime j) :
    IsPolyTime (fun w => cellAllowed (x w) (i w) (j w)) := by
  have hfront : IsPolyTime front := polyScan _ _ _
  have hrest : IsPolyTime rest := polyScan _ _ _
  have hn := ((hx.comp hrest).comp hrest).comp hfront
  have he : IsPolyTime (fun w => edgeHit (x w) (i w) (j w)) :=
    polyAnyF pairEqual_poly (polyPack hi hj)
      ((((hx.comp hrest).comp hrest).comp hrest).comp (polyScan pairStep (fun _ => []) false))
  have hlt {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime (fun w => decide ((a w).length < (b w).length)) := by
    simpa only [Function.comp_def, ← decide_not, not_le] using
      polyNotB ((polyPair ha hb).comp polyLengthLe)
  have h₁ := IsPolyTime.combine Bool.and (polyLengthEq hi hn)
    (polyLengthEq hj (hx.comp hfront))
  have h₂ := IsPolyTime.combine Bool.and (polyLengthEq hi ((hx.comp hrest).comp hfront))
    (polyLengthEq hj hn)
  have h₃ := IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (hlt hi hn) (hlt hj hn)) he
  exact IsPolyTime.combine Bool.or (IsPolyTime.combine Bool.or h₁ h₂) h₃

private def cell (c : Bits) (j : ℕ) : Bits :=
  if cellAllowed (firstFrame c) (afterFrame c) (List.replicate j false)
    then delimit (bitEncode (1 : ℕ)) else delimit (bitEncode (2 : ℕ))

private theorem cell_length (c : Bits) (j : ℕ) : (cell c j).length ≤ 5 := by
  unfold cell
  split <;> decide

private def row (c : Bits) : Bits :=
  delimit ((List.range ((vertexCount (firstFrame c)).length + 1)).flatMap (cell c))

private theorem row_length (c : Bits) :
    (row c).length ≤ 10 * ((vertexCount (firstFrame c)).length + 1) + 1 := by
  have hbound (l : List ℕ) : (l.flatMap (cell c)).length ≤ 5 * l.length := by
    induction l with
    | nil => simp
    | cons j l ih =>
      have hh := cell_length c j
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  have hh := hbound (List.range ((vertexCount (firstFrame c)).length + 1))
  simp only [List.length_range] at hh
  simp only [row, length_delimit]
  omega

private theorem vertexCount_poly : IsPolyTime vertexCount := by
  have hrest : IsPolyTime rest := polyScan _ _ _
  exact (hrest.comp hrest).comp (polyScan frontStep (fun _ => []) true)

private theorem polyZeros : IsPolyTime (fun x : Bits => List.replicate x.length false) := by
  simpa using polySize Polynomial.X

private theorem row_poly : IsPolyTime row := by
  have hp := cellAllowed_poly (polyFirstFrame.comp polyFirstFrame)
    (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyZeros)
  have hf : IsPolyTime (fun w => cell (firstFrame w) (afterFrame w).length) :=
    polyIte hp (polyConst (delimit (bitEncode (1 : ℕ))))
      (polyConst (delimit (bitEncode (2 : ℕ))))
  have hb (w : Bits) : (cell (firstFrame w) (afterFrame w).length).length ≤
      16 * (w.length + 1) := by
    have h := cell_length (firstFrame w) (afterFrame w).length
    omega
  have hn := polyAppend (polyFirstFrame.comp vertexCount_poly) (polyConst [false])
  convert
    (polyFlatRange hf hb ⟨Turing.idComputableInPolyTime bitEncode⟩ hn).comp polyDelimit using 1
  funext c
  simp [row]

private def matrixBits (x : Bits) : Bits :=
  (List.range ((vertexCount x).length + 1)).flatMap fun i =>
    row (delimit x ++ List.replicate i false)

private theorem matrixBits_encode (s t n : ℕ) (es : List (ℕ × ℕ)) :
    matrixBits (Cslib.Complexity.Path.encodeP s t n es) = bitEncode (matrix s t n es) := by
  have hn : vertexCount (Cslib.Complexity.Path.encodeP s t n es) = List.replicate n false := by
    simp [vertexCount, Cslib.Complexity.Path.encodeP, encodeE, unary_fields]
  simp only [matrixBits, hn, List.length_replicate, row, firstFrame_delimit]
  simp only [matrix,
    Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_map]
  apply List.flatMap_congr
  intro i hi
  congr 1
  apply List.flatMap_congr
  intro j hj
  simp only [cell, firstFrame_delimit, afterFrame_delimit, cellAllowed_encode]
  split <;> simp_all

private def convertPath (x : Bits) : Bits :=
  let size := bitEncode ((vertexCount x).length + 1)
  delimit size ++ (delimit [] ++ (delimit (matrixBits x) ++ size))

private theorem convertPath_poly : IsPolyTime convertPath := by
  have matrixBits_poly : IsPolyTime matrixBits := by
    have hf := (polyPack polyFirstFrame (polyAfterFrame.comp polyZeros)).comp row_poly
    have hb (w : Bits) :
        (row (delimit (firstFrame w) ++ List.replicate (afterFrame w).length false)).length ≤
          16 * (w.length + 1) := by
      have hh := row_length (delimit (firstFrame w) ++ List.replicate (afterFrame w).length false)
      simp only [firstFrame_delimit] at hh
      have h₁ := front_length (rest (rest (firstFrame w)))
      have h₂ := rest_length (rest (firstFrame w))
      have h₃ := rest_length (firstFrame w)
      have h₄ := length_frames w
      dsimp [vertexCount] at hh
      omega
    convert polyFlatRange (f := fun c i => row (delimit c ++ List.replicate i false))
      (by simpa only [Function.comp_def] using hf) hb ⟨Turing.idComputableInPolyTime bitEncode⟩
      (polyAppend vertexCount_poly (polyConst [false])) using 1
    funext x
    simp [matrixBits]
  have binaryLength_poly : IsPolyTime (fun x : Bits => bitEncode x.length) := by
    let component := Cslib.Complexity.PolynomialEncoding.UnaryNat.component false
    apply Cslib.Complexity.Host.isPolyTime_reduction (c := component)
      (cX := EmitSS.K.A) (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U)
      (start := .emit .hv) (done := .done) (Equiv.refl Bool)
      _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
    intro x
    obtain ⟨v, outputState, hr, hout, _⟩ :=
      Cslib.Complexity.PolynomialEncoding.UnaryNat.run_raw x.length [] false
        (Function.update (fun _ => []) EmitSS.K.A (x.map fun _ => EmitSS.U))
        (by simp [TM2Program.cnt]) (by simp) (by simp) (by simp) (by simp)
    refine ⟨v, outputState, ?_, ?_⟩
    · simpa [component, Cslib.Complexity.PolynomialEncoding.UnaryNat.component] using hr
    · simpa [component, Cslib.Complexity.PolynomialEncoding.UnaryNat.component] using hout
  have hn : IsPolyTime (fun x => bitEncode ((vertexCount x).length + 1)) := by
    simpa only [Function.comp_def, List.length_append, List.length_singleton] using
      (polyAppend vertexCount_poly (polyConst [false])).comp binaryLength_poly
  exact polyPack hn (polyPack (polyConst []) (polyPack matrixBits_poly hn))

private theorem convertPath_encode (s t n : ℕ) (es : List (ℕ × ℕ)) :
    convertPath (Cslib.Complexity.Path.encodeP s t n es) = bitEncode (fromPath s t n es) := by
  rw [convertPath, matrixBits_encode]
  have hn : (vertexCount (Cslib.Complexity.Path.encodeP s t n es)).length = n := by
    simp [vertexCount, Cslib.Complexity.Path.encodeP, encodeE, unary_fields]
  rw [hn]
  rfl

/-- **SAT reduces to STRONG CONNECTIVITY AUGMENTATION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND19]; Eswaran and Tarjan
(1976). -/
public theorem satDec_polyManyOneRed_strongConnectivityAugmentation :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec strongConnectivityAugmentationDec := by
  refine ⟨convertPath ∘ reduceHam, isPolyTime_reduceHam.comp convertPath_poly, fun x => ?_⟩
  have hrange : ∃ s t n es, reduceHam x = Cslib.Complexity.Path.encodeP s t n es ∧
      s < n ∧ t < n := by
    unfold reduceHam
    split
    · rename_i φ _
      exact ⟨_, _, _, _, rfl, Nat.lt_succ_of_le (hpT_mono (Nat.zero_le _)),
        Nat.lt_succ_self _⟩
    · exact ⟨0, 0, 2, [], rfl, by decide, by decide⟩
  obtain ⟨s, t, n, es, hx, hs, ht⟩ := hrange
  rw [satDec_eq_hamPathDec_reduceHam, Function.comp_apply, hx, convertPath_encode,
    Bool.eq_iff_iff, hamPathDec_encodeP, strongConnectivityAugmentationDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq, fromPath_wellFormed, true_and]
  exact ⟨fun ⟨_, hp⟩ => feasible_of_path hs ht hp, path_of_feasible hs ht⟩

end MetaMathlibExt.Complexity.NPComplete.StrongConnectivityAugmentation
