/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Biology.ComputationalBiology.ShortestSuperstringGreedyDefs
import CSLibExt.Biology.ComputationalBiology.ShortestSuperstringMGreedy
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# GREEDY is a 4-approximation

On a nonempty substring-free family without repetitions, every maximum-overlap greedy run
returns a common superstring of length at most four times the optimum.

## References

* [A. Blum, T. Jiang, M. Li, J. Tromp and M. Yannakakis, *Linear approximation of shortest
  superstrings* (Section 5, Theorem 12)][blum1994linear]
-/

set_option autoImplicit false

namespace WantedExt.Biology.ComputationalBiology.ShortestSuperstringGreedyWanted

variable {α : Type*} [DecidableEq α]

/-! ### Prices for the two copies of a culprit -/

-- A slot at one end of a path: its string, its side (left = false), and its price.
private abbrev Slot (α : Type*) := List α × Bool × ℕ

-- Right-to-left edges are excluded: in particular a marked path cannot charge its self-overlap.
private def Covered (O I : List (Slot α)) : Prop :=
  ∀ a ∈ O, ∀ b ∈ I, a.2.1 ≤ b.2.1 → overlap a.1 b.1 ≤ a.2.2 + b.2.2

-- Split a greedy edge's overlap between its two endpoints. The Monge inequality ensures
-- that every lower bound on the first price fits every upper bound on that price.
private theorem split_price {O I : List (Slot α)} (hc : Covered O I) (x y : List α)
    (u v : Bool) (hvu : v ≤ u)
    (hx : ∀ b ∈ I, u ≤ b.2.1 → overlap x b.1 ≤ overlap x y)
    (hy : ∀ a ∈ O, a.2.1 ≤ v → overlap a.1 y ≤ overlap x y) :
    ∃ p q : ℕ, p + q = overlap x y ∧ Covered ((x, u, p) :: O) ((y, v, q) :: I) := by
  classical
  let req (b : Slot α) := if u ≤ b.2.1 then overlap x b.1 - b.2.2 else 0
  let p := I.toFinset.sup req
  have hp (k : ℕ) (h : ∀ b ∈ I, u ≤ b.2.1 → overlap x b.1 ≤ k + b.2.2) : p ≤ k := by
    apply Finset.sup_le
    intro b hb
    dsimp only [req]
    split_ifs with hu
    · have := h b (List.mem_toFinset.mp hb) hu
      omega
    · exact Nat.zero_le _
  have hpo := hp (overlap x y) fun b hb hu => (hx b hb hu).trans (Nat.le_add_right _ _)
  refine ⟨p, overlap x y - p, by omega, ?_⟩
  intro a ha b hb hab
  rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
  · change overlap x y ≤ p + (overlap x y - p)
    omega
  · have h := Finset.le_sup (f := req) (List.mem_toFinset.mpr hb)
    have h' : overlap x b.1 - b.2.2 ≤ p := by simpa [req, hab, p] using h
    change overlap x b.1 ≤ p + b.2.2
    omega
  · have h := hy a ha hab
    have h' := hp (overlap x y + a.2.2 - overlap a.1 y) fun b hb hu => by
      have := monge x y a.1 b.1 (hx b hb hu) h
      have := hc a ha b hb (le_trans hab (le_trans hvu hu))
      omega
    change overlap a.1 y ≤ a.2.2 + (overlap x y - p)
    omega
  · exact hc a ha b hb hab

private abbrev Key (α : Type*) := List α × Bool

private def key (a : Slot α) : Key α := (a.1, a.2.1)

private def fees (O : List (Slot α)) := (O.map fun a => a.2.2).sum

private structure Bill (O I : List (Key α)) (cost : ℕ) : Prop where
  witness : ∃ A B : List (Slot α), (A.map key).Perm O ∧ (B.map key).Perm I ∧
    Covered A B ∧ fees A + fees B = cost

private theorem Bill.perm {O I O' I' : List (Key α)} {k : ℕ} (h : Bill O I k)
    (ho : O.Perm O') (hi : I.Perm I') : Bill O' I' k := by
  obtain ⟨A, B, ha, hb, hc, hk⟩ := h.witness
  exact ⟨A, B, ha.trans ho, hb.trans hi, hc, hk⟩

private theorem Bill.insert {O I : List (Key α)} {k : ℕ} (h : Bill O I k) (x y : List α)
    (u v : Bool) (hvu : v ≤ u)
    (hx : ∀ b ∈ I, u ≤ b.2 → overlap x b.1 ≤ overlap x y)
    (hy : ∀ a ∈ O, a.2 ≤ v → overlap a.1 y ≤ overlap x y) :
    Bill ((x, u) :: O) ((y, v) :: I) (k + overlap x y) := by
  obtain ⟨A, B, ha, hb, hc, hk⟩ := h.witness
  obtain ⟨p, q, hpq, hc'⟩ := split_price hc x y u v hvu
    (fun b hm => hx (key b) (hb.subset (List.mem_map_of_mem hm)))
    (fun a hm => hy (key a) (ha.subset (List.mem_map_of_mem hm)))
  refine ⟨(_, u, p) :: A, (_, v, q) :: B, ha.cons _, hb.cons _, hc', ?_⟩
  simp only [fees, List.map_cons, List.sum_cons] at hk ⊢
  omega

private theorem Bill.mark {O I : List (Key α)} {k : ℕ} (h : Bill O I k) (x : List α)
    (hx : ∀ b ∈ I, overlap x b.1 ≤ overlap x x)
    (hy : ∀ a ∈ O, overlap a.1 x ≤ overlap x x) :
    Bill ((x, false) :: O) ((x, true) :: I) (k + 2 * overlap x x) := by
  obtain ⟨A, B, ha, hb, hc, hk⟩ := h.witness
  let p := overlap x x
  refine ⟨(x, false, p) :: A, (x, true, p) :: B, ha.cons _, hb.cons _, ?_, ?_⟩
  · intro a ha' b hb' hab
    rcases List.mem_cons.mp ha' with rfl | ha' <;> rcases List.mem_cons.mp hb' with rfl | hb'
    · exact Nat.le_add_right _ _
    · exact (hx (key b) (hb.subset (List.mem_map_of_mem hb'))).trans (Nat.le_add_right _ _)
    · exact (hy (key a) (ha.subset (List.mem_map_of_mem ha'))).trans (Nat.le_add_left _ _)
    · exact hc a ha' b hb' hab
  · simp only [fees, List.map_cons, List.sum_cons] at hk ⊢
    omega

private def rekey (f : List α → List α) (a : Key α) : Key α := (f a.1, a.2)

private theorem Bill.map {O I : List (Key α)} {k : ℕ} (h : Bill O I k) (f g : List α → List α)
    (he : ∀ a ∈ O, ∀ b ∈ I, overlap (f a.1) (g b.1) ≤ overlap a.1 b.1) :
    Bill (O.map (rekey f)) (I.map (rekey g)) k := by
  obtain ⟨A, B, ha, hb, hc, hk⟩ := h.witness
  let lift (t : List α → List α) (a : Slot α) : Slot α := (t a.1, a.2)
  refine ⟨A.map (lift f), B.map (lift g), ?_, ?_, ?_, ?_⟩
  · simpa only [List.map_map, Function.comp_def, key, lift, rekey] using ha.map (rekey f)
  · simpa only [List.map_map, Function.comp_def, key, lift, rekey] using hb.map (rekey g)
  · intro a ha' b hb' hab
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb'
    exact (he (key a₀) (ha.subset (List.mem_map_of_mem ha₀)) (key b₀)
      (hb.subset (List.mem_map_of_mem hb₀))).trans (hc a₀ ha₀ b₀ hb₀ hab)
  · simpa only [fees, List.map_map, Function.comp_def, lift] using hk

/-! ### Recording the first preferred self-overlap on each path -/

private abbrev PathState (α : Type*) := List α × Bool

-- Only a path containing no previously marked string can contribute another culprit.
private def Eligible (L : List (PathState α)) (o : ℕ) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, a.1 ≠ b.1 ∨ a.2 = false → overlap a.1 b.1 ≤ o

private inductive Trace : List (PathState α) → List α → Prop
  | stop (x : List α) : Trace [(x, true)] x
  | perm {L L' r} : L.Perm L' → Trace L' r → Trace L r
  | mark {x L r} : Eligible ((x, false) :: L) (overlap x x) →
      Trace ((x, true) :: L) r → Trace ((x, false) :: L) r
  | join {x y : List α} {d e : Bool} {L r} :
      Eligible ((x, d) :: (y, e) :: L) (overlap x y) →
      (x :: y :: L.map Prod.fst).Nodup →
      (mergeStr x y ∉ L.map Prod.fst) →
      (∀ z ∈ L.map Prod.fst, overlap (mergeStr x y) z = overlap y z) →
      (∀ z ∈ L.map Prod.fst, overlap z (mergeStr x y) = overlap z x) →
      overlap (mergeStr x y) (mergeStr x y) = overlap y x →
      Trace ((mergeStr x y, d || e) :: L) r → Trace ((x, d) :: (y, e) :: L) r

private def tagged (d : List α → Bool) (L : List (List α)) := L.map fun x => (x, d x)

private theorem mark_before {W : List (List α)} {r : List α} {o : ℕ} (hnd : W.Nodup)
    (hoff : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → overlap x y ≤ o)
    (go : ∀ d, Eligible (tagged d W) o → Trace (tagged d W) r) (d : List α → Bool) :
    Trace (tagged d W) r := by
  classical
  let C := W.toFinset.filter fun x => d x = false
  by_cases h : ∀ x ∈ C, overlap x x ≤ o
  · apply go
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    by_cases hxy : x = y
    · subst y
      exact h x (by simpa [C, hx] using hab.resolve_left (not_not.mpr rfl))
    · exact hoff x hx y hy hxy
  · push Not at h
    obtain ⟨w, hw, hwo⟩ := h
    obtain ⟨x, hx, hbest⟩ := C.exists_max_image (fun z => overlap z z) ⟨w, hw⟩
    obtain ⟨hxW, hdx⟩ := Finset.mem_filter.mp hx
    replace hxW := List.mem_toFinset.mp hxW
    let D (z : List α) := if z = x then true else d z
    have hD : W.toFinset.filter (fun z => D z = false) = C.erase x := by
      ext z
      by_cases e : z = x <;> simp [C, D, e, and_comm]
    have he : Eligible (tagged d W) (overlap x x) := by
      intro a ha b hb hab
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
      by_cases e : a₀ = b₀
      · subst b₀
        exact hbest _ (by simpa [C, ha₀] using hab.resolve_left (not_not.mpr rfl))
      · exact (hoff _ ha₀ _ hb₀ e).trans (hwo.le.trans (hbest _ hw))
    have hp := (List.perm_cons_erase hxW).map fun z => (z, d z)
    have hp' := (List.perm_cons_erase hxW).map fun z => (z, D z)
    have hs : tagged D (W.erase x) = tagged d (W.erase x) := by
      apply List.map_congr_left
      intro z hz
      simp [D, (hnd.mem_erase_iff.mp hz).1]
    change (tagged d W).Perm ((x, d x) :: tagged d (W.erase x)) at hp
    change (tagged D W).Perm ((x, D x) :: tagged D (W.erase x)) at hp'
    rw [hdx] at hp
    rw [show D x = true by simp [D], hs] at hp'
    exact .perm hp (.mark (fun a ha b hb => he _ (hp.symm.subset ha) _ (hp.symm.subset hb))
      (.perm hp'.symm (mark_before hnd hoff go D)))
termination_by (W.toFinset.filter fun x => d x = false).card
decreasing_by rw [hD]; exact Finset.card_erase_lt_of_mem hx

private theorem traced {S : List (List α)} {r : List α} (hr : GreedyReaches S r) :
    ∀ d : List α → Bool, S.Nodup → SubstringFree S → Trace (tagged d S) r := by
  induction hr with
  | single x =>
    intro d _ _
    cases h : d x with
    | true => simpa [tagged, h] using Trace.stop x
    | false =>
      simpa [tagged, h] using Trace.mark (L := []) (by simp [Eligible]) (Trace.stop x)
  | step L i j hij hmax r _ ih =>
    intro d hnd hfree
    let x := L.get i
    let y := L.get j
    let R := eraseTwo L i j
    have hp : L.Perm (x :: y :: R) := perm_eraseTwo _ hij
    have hoff : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → overlap a b ≤ overlap x y := by
      intro a ha b hb hab
      obtain ⟨i', rfl⟩ := List.mem_iff_get.mp ha
      obtain ⟨j', rfl⟩ := List.mem_iff_get.mp hb
      exact hmax i' j' (fun e => hab (congrArg L.get e))
    have hn := hp.nodup_iff.mp hnd
    have hf : SubstringFree (x :: y :: R) := fun a ha b hb =>
      hfree a (hp.symm.subset ha) b (hp.symm.subset hb)
    obtain ⟨hn', hf', hi', ho', hs'⟩ := merge_inv hn hf (fun z hz =>
      hoff _ (L.get_mem i) _ (hp.symm.subset (by simp [hz]))
        (fun (e : x = z) => (List.nodup_cons.mp hn).1 (List.mem_cons_of_mem _ (e ▸ hz))))
    have hm := (List.nodup_cons.mp hn').1
    apply mark_before hnd hoff _ d
    intro D he
    let m := mergeStr x y
    let D' (z : List α) := if z = m then D x || D y else D z
    have hD : tagged D' R = tagged D R := by
      apply List.map_congr_left
      intro z hz
      simp [D', show z ≠ m from fun e => hm (show m ∈ R from e ▸ hz)]
    have hnxt := ih D' hn' hf'
    change Trace ((m, D' m) :: tagged D' R) r at hnxt
    rw [show D' m = (D x || D y) by simp [D'], hD] at hnxt
    have hp' := hp.map fun z => (z, D z)
    apply Trace.perm hp'
    have hwords : (tagged D R).map Prod.fst = R := by simp [tagged, Function.comp_def]
    exact Trace.join (L := tagged D R)
      (fun a ha b hb => he _ (hp'.symm.subset ha) _ (hp'.symm.subset hb))
      (by rwa [hwords]) (by rwa [hwords]) (by rwa [hwords]) (by rwa [hwords]) hs' hnxt

/-! ### Distributing a merge between the left and right assignments -/

-- A middle string participates in both assignments. Once marked, its path keeps only
-- a left incoming slot and a right outgoing slot.
private inductive Paint
  | one (side : Bool) | both | cut
  deriving DecidableEq

private abbrev Piece (α : Type*) := List α × Paint

private def state (a : Piece α) : PathState α := (a.1, decide (a.2 = .cut))

private def ends (o : Bool) (x : List α) : Paint → List (Key α)
  | .one c => [(x, c)]
  | .both => [(x, false), (x, true)]
  | .cut => [(x, o)]

private def keys (o : Bool) (K : List (Piece α)) := K.flatMap fun a => ends o a.1 a.2

omit [DecidableEq α] in
private theorem word_of_key {o : Bool} {K : List (Piece α)} {a : Key α} (ha : a ∈ keys o K) :
    a.1 ∈ K.map Prod.fst := by
  obtain ⟨⟨x, c⟩, hx, h⟩ := List.mem_flatMap.mp ha
  have : a.1 = x := by cases c <;> simp_all [ends]; grind
  rw [this]
  exact List.mem_map_of_mem (f := Prod.fst) hx

private def middle (K : List (Piece α)) := (K.filter fun a => a.2 = .both).map Prod.fst
private def mass (K : List (Piece α)) := tlen (K.map Prod.fst) + tlen (middle K)

private theorem map_keys {K : List (Piece α)} {m z : List α} (hm : m ∉ K.map Prod.fst)
    (c : Paint) (o : Bool) : (keys o ((m, c) :: K)).map (rekey (fun a => if a = m then z else a)) =
      ends o z c ++ keys o K := by
  change ((ends o m c ++ keys o K).map _) = _
  rw [List.map_append]
  congr 1
  · cases c <;> simp [ends, rekey]
  · apply List.map_congr_left (g := id) (l := keys o K) _ |>.trans (List.map_id _)
    intro a ha
    have hn : a.1 ≠ m := fun e => hm (e ▸ word_of_key ha)
    simp [rekey, hn]

private theorem unmerge_bill {x y : List α} {K : List (Piece α)} {k : ℕ} {c : Paint}
    (h : Bill (keys true ((mergeStr x y, c) :: K)) (keys false ((mergeStr x y, c) :: K)) k)
    (hm : mergeStr x y ∉ K.map Prod.fst)
    (ho : ∀ z ∈ K.map Prod.fst, overlap (mergeStr x y) z = overlap y z)
    (hi : ∀ z ∈ K.map Prod.fst, overlap z (mergeStr x y) = overlap z x)
    (hs : overlap (mergeStr x y) (mergeStr x y) = overlap y x) :
    Bill (ends true y c ++ keys true K) (ends false x c ++ keys false K) k := by
  let m := mergeStr x y
  rw [← map_keys hm c true, ← map_keys hm c false]
  apply h.map
  intro a ha b hb
  have ha' : a.1 = m ∨ a.1 ∈ K.map Prod.fst := List.mem_cons.mp (word_of_key ha)
  have hb' : b.1 = m ∨ b.1 ∈ K.map Prod.fst := List.mem_cons.mp (word_of_key hb)
  split_ifs with ea eb eb
  · simp only [ea, eb, hs, le_refl]
  · rw [ea, ho _ (hb'.resolve_left eb)]
  · rw [eb, hi _ (ha'.resolve_left ea)]
  · exact le_rfl

private def leftChild (d : Bool) (c : Paint) := if c = .cut ∧ !d then .one false else c
private def rightChild (e : Bool) (c : Paint) := if c = .cut ∧ !e then .one true else c
private def copies (c : Paint) := if c = .both then 2 else 1

private theorem split_bill {O I : List (Key α)} {x y : List α} {k : ℕ} (d e : Bool) (c : Paint)
    (hc : decide (c = .cut) = (d || e))
    (h : Bill (ends true y c ++ O) (ends false x c ++ I) k)
    (hx : ∀ b ∈ I, overlap x b.1 ≤ overlap x y) (hy : ∀ a ∈ O, overlap a.1 y ≤ overlap x y)
    (hxx : d = false → overlap x x ≤ overlap x y) (hyy : e = false → overlap y y ≤ overlap x y) :
    Bill (ends true x (leftChild d c) ++ (ends true y (rightChild e c) ++ O))
      (ends false x (leftChild d c) ++ (ends false y (rightChild e c) ++ I))
      (k + copies c * overlap x y) := by
  have one (u v : Bool) (huv : v ≤ u)
      (hu : ∀ b ∈ ends false x c, u ≤ b.2 → overlap x b.1 ≤ overlap x y)
      (hv : ∀ a ∈ ends true y c, a.2 ≤ v → overlap a.1 y ≤ overlap x y) :=
    h.insert x y u v huv
      (fun b hb hle => (List.mem_append.mp hb).elim (fun hb => hu b hb hle) (fun hb => hx b hb))
      (fun a ha hle => (List.mem_append.mp ha).elim (fun ha => hv a ha hle) (fun ha => hy a ha))
  cases c with
  | one s =>
    obtain ⟨rfl, rfl⟩ : d = false ∧ e = false := by simpa using hc.symm
    have h₁ := one s s le_rfl (by simp [ends, hxx]) (by simp [ends, hyy])
    simpa [ends, leftChild, rightChild, copies] using
      h₁.perm (List.Perm.refl _) (List.Perm.swap _ _ I)
  | cut =>
    cases d <;> cases e <;> try contradiction
    all_goals
      first
      | have h₁ := one false false le_rfl (by simp [ends, hxx]) (by simp [ends])
        simpa [ends, leftChild, rightChild, copies] using
          h₁.perm (List.Perm.refl _) (List.Perm.swap _ _ I)
      | have h₁ := one true true le_rfl (by simp [ends]) (by simp [ends, hyy])
        simpa [ends, leftChild, rightChild, copies] using
          h₁.perm (List.Perm.refl _) (List.Perm.swap _ _ I)
      | have h₁ := one true false (by decide) (by simp [ends]) (by simp [ends])
        simpa [ends, leftChild, rightChild, copies] using
          h₁.perm (List.Perm.refl _) (List.Perm.swap _ _ I)
  | both =>
    obtain ⟨rfl, rfl⟩ : d = false ∧ e = false := by simpa using hc.symm
    have h₁ := one true true le_rfl (by simp [ends, hxx]) (by simp [ends, hyy])
    have h₂ := h₁.insert x y false false le_rfl (by
      intro b hb _
      change b ∈ (y,true) :: (x,false) :: (x,true) :: I at hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | rfl | rfl | hb
      exacts [le_rfl, hxx rfl, hxx rfl, hx _ hb]) (by
      intro a ha _
      change a ∈ (x,true) :: (y,false) :: (y,true) :: O at ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | rfl | rfl | ha
      exacts [le_rfl, hyy rfl, hyy rfl, hy _ ha])
    simp only [ends, List.cons_append, List.nil_append] at h₂
    have hp (a b c' d' : Key α) : (a :: b :: c' :: d' :: I).Perm (c' :: d' :: a :: b :: I) :=
      (List.perm_append_comm (l₁ := [a,b]) (l₂ := [c',d'])).append_right I
    simpa [leftChild, rightChild, ends, copies, Nat.two_mul, Nat.add_assoc] using
      h₂.perm (List.Perm.refl _) (hp _ _ _ _)

/-! ### The MGREEDY run on the middle strings -/

private def Closed (S T : List (List α)) : Prop := ∀ W, W.Perm S → ∀ F,
  MGreedyReaches W F (T ++ F)

private theorem Closed.perm {S S' T : List (List α)} (h : Closed S T) (hp : S.Perm S') :
    Closed S' T := fun W hW => h W (hW.trans hp.symm)

private theorem Closed.finish {x : List α} {S T : List (List α)} (h : Closed S T)
    (hm : ∀ a ∈ x :: S, ∀ b ∈ x :: S, overlap a b ≤ overlap x x) :
    Closed (x :: S) (T ++ [x]) := by
  intro W hp F
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hp.symm.subset List.mem_cons_self)
  have hp' := (List.getElem_cons_eraseIdx_perm i.isLt).trans hp
  change (W.get i :: W.eraseIdx i).Perm _ at hp'
  rw [hi] at hp'
  rw [List.append_assoc, List.singleton_append]
  apply MGreedyReaches.finish _ _ i
  · intro i' j'; rw [hi]
    exact hm _ (hp.subset (W.get_mem _)) _ (hp.subset (W.get_mem _))
  · simpa only [hi] using h _ hp'.cons_inv (x :: F)

private theorem Closed.join {x y : List α} {S T : List (List α)} (h : Closed (mergeStr x y :: S) T)
    (hne : x ≠ y) (hm : ∀ a ∈ x :: y :: S, ∀ b ∈ x :: y :: S, overlap a b ≤ overlap x y) :
    Closed (x :: y :: S) T := by
  intro W hp F
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hp.symm.subset List.mem_cons_self)
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp (hp.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
  have hij : i ≠ j := fun e => hne (hi.symm.trans ((congrArg W.get e).trans hj))
  have hp' := (perm_eraseTwo W hij).symm.trans hp
  rw [hi, hj] at hp'
  apply MGreedyReaches.mergeStep _ _ i j hij
  · intro i' j'; rw [hi, hj]
    exact hm _ (hp.subset (W.get_mem _)) _ (hp.subset (W.get_mem _))
  · rw [hi, hj]; exact h _ (hp'.cons_inv.cons_inv.cons _) F

omit [DecidableEq α] in
private theorem mem_middle {K : List (Piece α)} {x : List α} (hx : x ∈ middle K) :
    (x, false) ∈ K.map state := by
  obtain ⟨⟨w,c⟩, hz, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hz, hc⟩ := List.mem_filter.mp hz
  simp only [decide_eq_true_eq] at hc
  exact List.mem_map.mpr ⟨_, hz, by simp [state, hc]⟩

omit [DecidableEq α] in
private theorem middle_perm {K K' : List (Piece α)} (h : K.Perm K') : (middle K).Perm (middle K') :=
  (h.filter _).map _

omit [DecidableEq α] in
private theorem mass_perm {K K' : List (Piece α)} (h : K.Perm K') : mass K = mass K' := by
  exact congrArg₂ (· + ·) (((h.map Prod.fst).map List.length).sum_eq)
    (((middle_perm h).map List.length).sum_eq)

private def backs (T : List (List α)) := (T.map fun t => overlap t t).sum

-- `T` consists of the marked strings. Their self-overlaps are charged at most twice,
-- but the second copy of each marked string also pays its full length on the left.
private structure Account (K : List (Piece α)) (r : List α) : Prop where
  certificate : ∃ T k, Closed (middle K) T ∧ Bill (keys true K) (keys false K) k ∧
    r.length + k + tlen T ≤ mass K + 2 * backs T

private theorem Account.perm {K K' : List (Piece α)} {r : List α} (h : Account K r)
    (hp : K.Perm K') : Account K' r := by
  obtain ⟨T, k, hm, hb, hc⟩ := h.certificate
  exact ⟨T, k, hm.perm (middle_perm hp), hb.perm (hp.flatMap_right _) (hp.flatMap_right _),
    mass_perm hp ▸ hc⟩

private theorem pull_head {β γ : Type*} {K : List β} {f : β → γ} {a : γ} {L : List γ}
    (h : (K.map f).Perm (a :: L)) : ∃ b P, f b = a ∧ K.Perm (b :: P) ∧ (P.map f).Perm L := by
  classical
  obtain ⟨b, hb, he⟩ := List.mem_map.mp (h.symm.subset List.mem_cons_self)
  have hp := List.perm_cons_erase hb
  have he' := (hp.map f).symm.trans h
  rw [List.map_cons, he] at he'
  exact ⟨b, _, he, hp, he'.cons_inv⟩

omit [DecidableEq α] in
private theorem mass_cons (x : List α) (c : Paint) (K : List (Piece α)) :
    mass ((x,c) :: K) = copies c * x.length + mass K := by
  cases c <;> simp [mass, middle, copies, tlen, Nat.two_mul] <;> omega

private theorem Account.mark {x : List α} {K : List (Piece α)} {r : List α}
    (h : Account ((x,.cut) :: K) r) (hm : Eligible ((x,false) :: K.map state) (overlap x x)) :
    Account ((x,.both) :: K) r := by
  obtain ⟨T, k, hT, hb, hc⟩ := h.certificate
  have hi (o) {a : Key α} (ha : a ∈ keys o ((x,.cut) :: K)) :
      ∃ b ∈ (x,false) :: K.map state, b.1 = a.1 := by
    have := word_of_key ha
    simpa [List.mem_map, state, eq_comm] using this
  have h1 : ∀ b ∈ keys false ((x,.cut) :: K), overlap x b.1 ≤ overlap x x := by
    intro b hb; obtain ⟨b', hb', he⟩ := hi false hb
    exact he ▸ hm _ List.mem_cons_self _ hb' (Or.inr rfl)
  have h2 : ∀ a ∈ keys true ((x,.cut) :: K), overlap a.1 x ≤ overlap x x := by
    intro a ha; obtain ⟨a', ha', he⟩ := hi true ha
    by_cases e : a'.1 = x
    · rw [← he, e]
    · exact he ▸ hm _ ha' _ List.mem_cons_self (Or.inl e)
  have hT' : Closed (x :: middle K) (T ++ [x]) := by
    apply Closed.finish (by simpa [middle] using hT)
    have hs : ∀ z ∈ x :: middle K, (z,false) ∈ (x,false) :: K.map state := by
      intro z hz; rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_middle hz)
    exact fun a ha b hb => hm _ (hs a ha) _ (hs b hb) (Or.inr rfl)
  refine ⟨T ++ [x], k + 2 * overlap x x, by simpa [middle] using hT',
    (hb.mark x h1 h2).perm (List.Perm.refl _) (List.Perm.swap _ _ _), ?_⟩
  rw [mass_cons] at hc ⊢
  simp only [tlen, backs, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero] at hc ⊢
  simp only [copies, reduceCtorEq, ↓reduceIte, one_mul] at hc ⊢
  omega

private theorem Account.join {x y : List α} {K : List (Piece α)} {r : List α} {c : Paint}
    {d e : Bool} (hp : decide (c = .cut) = (d || e)) (h : Account ((mergeStr x y,c) :: K) r)
    (hm : Eligible ((x,d) :: (y,e) :: K.map state) (overlap x y))
    (hn : (x :: y :: K.map Prod.fst).Nodup) (hnew : mergeStr x y ∉ K.map Prod.fst)
    (ho : ∀ z ∈ K.map Prod.fst, overlap (mergeStr x y) z = overlap y z)
    (hi : ∀ z ∈ K.map Prod.fst, overlap z (mergeStr x y) = overlap z x)
    (hs : overlap (mergeStr x y) (mergeStr x y) = overlap y x) :
    Account ((x,leftChild d c) :: (y,rightChild e c) :: K) r := by
  obtain ⟨T, k, hT, hb, hc⟩ := h.certificate
  obtain ⟨⟨hxy, hxK⟩, hyK, _⟩ := by simpa only [List.nodup_cons, List.mem_cons, not_or] using hn
  have mx : (x,d) ∈ (x,d) :: (y,e) :: K.map state := by simp
  have my : (y,e) ∈ (x,d) :: (y,e) :: K.map state := by simp
  have mr {z} (hz : z ∈ K.map Prod.fst) : ∃ v, (z,v) ∈ (x,d) :: (y,e) :: K.map state := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := state) ha))⟩
  refine ⟨T, k + copies c * overlap x y, ?_, ?_, ?_⟩
  · cases c with
    | both =>
      obtain ⟨rfl, rfl⟩ : d = false ∧ e = false := by simpa using hp.symm
      simp only [middle, List.filter_cons_of_pos, decide_true, List.map_cons] at hT
      have hsub : ∀ a ∈ x :: y :: middle K, (a,false) ∈ (x,false) :: (y,false) :: K.map state := by
        intro a ha
        simp only [List.mem_cons] at ha ⊢
        rcases ha with rfl | rfl | ha
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (mem_middle ha))
      simpa [leftChild, rightChild, middle] using Closed.join hT hxy
        (fun a ha b hb => hm _ (hsub _ ha) _ (hsub _ hb) (Or.inr rfl))
    | one s => simpa [middle, leftChild, rightChild] using hT
    | cut => cases d <;> cases e <;> simpa [middle, leftChild, rightChild] using hT
  · apply split_bill d e c hp (unmerge_bill hb hnew ho hi hs)
    · intro b hbi
      obtain ⟨v, hv⟩ := mr (word_of_key hbi)
      exact hm _ mx (b.1,v) hv (Or.inl (fun (he : x = b.1) => hxK (he ▸ word_of_key hbi)))
    · intro a hao
      obtain ⟨v, hv⟩ := mr (word_of_key hao)
      exact hm (a.1,v) hv _ my (Or.inl (fun (he : a.1 = y) => hyK (he ▸ word_of_key hao)))
    · exact fun hd => hm _ mx _ mx (Or.inr hd)
    · exact fun he => hm _ my _ my (Or.inr he)
  · rw [mass_cons] at hc
    rw [mass_cons, mass_cons]
    have hl := length_mergeStr x y
    cases c <;> cases d <;> cases e <;>
      simp [leftChild, rightChild, copies, Nat.two_mul] at hp hc ⊢ <;> omega

private theorem account_of_trace {L : List (PathState α)} {r : List α} (h : Trace L r) :
    ∃ K : List (Piece α), (K.map state).Perm L ∧ Account K r := by
  induction h with
  | stop x =>
    refine ⟨[(x,.cut)], List.Perm.refl _, ⟨[], 0, ?_, ?_, ?_⟩⟩
    · intro W hp F; rw [hp.eq_nil]; exact .done F
    · exact ⟨[(x,true,0)], [(x,false,0)], List.Perm.refl _, List.Perm.refl _,
        by simp [Covered], rfl⟩
    · simp [mass, middle, tlen, backs]
  | perm hp _ ih =>
    obtain ⟨K, hK, hc⟩ := ih
    exact ⟨K, hK.trans hp.symm, hc⟩
  | @mark x L r hm _ ih =>
    obtain ⟨K, hK, hc⟩ := ih
    obtain ⟨⟨w,c⟩, P, he, hp, hP⟩ := pull_head hK
    obtain ⟨hw, hc'⟩ : w = x ∧ c = .cut := by simpa [state] using he
    subst w c
    have hm' := hP.cons (x,false)
    refine ⟨(x,.both) :: P, hP.cons _, (hc.perm hp).mark ?_⟩
    exact fun a ha b hb => hm a (hm'.subset ha) b (hm'.subset hb)
  | @join x y d e L r hm hn hnew ho hi hs _ ih =>
    obtain ⟨K, hK, hc⟩ := ih
    obtain ⟨⟨w,c⟩, P, he, hp, hP⟩ := pull_head hK
    obtain ⟨rfl, he'⟩ : w = mergeStr x y ∧ decide (c = .cut) = (d || e) := Prod.mk.inj he
    have hm' := (hP.cons (y,e)).cons (x,d)
    have hw : (P.map Prod.fst).Perm (L.map Prod.fst) := by
      simpa only [List.map_map, Function.comp_def, state] using hP.map Prod.fst
    refine ⟨_, ?_, (hc.perm hp).join he' (fun a ha b hb => hm _ (hm'.subset ha) _ (hm'.subset hb))
      (((hw.cons y).cons x).nodup_iff.mpr hn) (fun hz => hnew (hw.subset hz))
      (fun z hz => ho z (hw.subset hz)) (fun z hz => hi z (hw.subset hz)) hs⟩
    cases c <;> cases d <;> cases e <;> simp_all [state, leftChild, rightChild]

/-! ### Paying for the two assignments with a shortest superstring -/

private theorem path_paid (π : List (List α)) (A B : List (Slot α))
    (ha : (A.map Prod.fst).Perm π) (hb : (B.map Prod.fst).Perm π)
    (hc : ∀ a ∈ A, ∀ b ∈ B, overlap a.1 b.1 ≤ a.2.2 + b.2.2) (z : List α) (p : ℕ)
    (hz : ∀ b ∈ B, overlap z b.1 ≤ p + b.2.2) : pathOv (z :: π) ≤ p + fees A + fees B := by
  induction π generalizing A B z p with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    obtain ⟨a, A', hax, hA, ha'⟩ := pull_head ha
    obtain ⟨b, B', hbx, hB, hb'⟩ := pull_head hb
    have hs {a'} (h : a' ∈ A') := hA.symm.subset (List.mem_cons_of_mem a h)
    have ht {b'} (h : b' ∈ B') := hB.symm.subset (List.mem_cons_of_mem b h)
    have he := hz b (hB.symm.subset List.mem_cons_self)
    have hrec := ih A' B' ha' hb' (fun a' h b' h' => hc _ (hs h) _ (ht h')) a.1 a.2.2
      (fun b' h => hc _ (hA.symm.subset List.mem_cons_self) _ (ht h))
    rw [hax] at hrec; rw [hbx] at he
    change overlap z x + pathOv (x :: l) ≤ _
    have eA : fees A = a.2.2 + fees A' := (hA.map _).sum_eq
    have eB : fees B = b.2.2 + fees B' := (hB.map _).sum_eq
    omega

private def side (c : Bool) (K : List (Key α)) := (K.filter fun a => a.2 == c).map Prod.fst
private def sideSlots (c : Bool) (A : List (Slot α)) := A.filter fun a => a.2.1 == c

omit [DecidableEq α] in
private theorem side_sub (K : List (Piece α)) (c : Bool) :
    (side c (keys true K)).Sublist (K.map Prod.fst) := by
  induction K with
  | nil => exact .slnil
  | cons a K ih =>
    obtain ⟨w, t⟩ := a
    have h₁ := ih.cons w
    have h₂ := ih.cons_cons w
    cases t with
    | one b => cases b <;> cases c <;> first | exact h₁ | exact h₂
    | both => cases c <;> exact h₂
    | cut => cases c <;> first | exact h₁ | exact h₂

omit [DecidableEq α] in
private theorem side_mass (K : List (Piece α)) :
    tlen (side false (keys true K)) + tlen (side true (keys true K)) = mass K := by
  induction K with
  | nil => rfl
  | cons a K ih =>
    obtain ⟨w,c⟩ := a
    rw [mass_cons, ← ih]
    cases c with
    | one b => cases b <;> simp [keys, ends, side, tlen, copies] <;> omega
    | both => simp [keys, ends, side, tlen, copies, Nat.two_mul]; omega
    | cut => simp [keys, ends, side, tlen, copies]; omega

private theorem side_bound {K : List (Key α)} {A B : List (Slot α)}
    (ha : (A.map key).Perm K) (hb : (B.map key).Perm K) (hc : Covered A B) (c : Bool)
    {x : List α} (hnd : (side c K).Nodup) (hf : SubstringFree (side c K))
    (hx : IsSuperstring x (side c K)) : tlen (side c K) ≤ x.length + fees (sideSlots c A) +
      fees (sideSlots c B) := by
  obtain ⟨π, hπ, d, _, hlen⟩ := exists_path x _ hnd hf hx
  have hs {Z : List (Slot α)} (hZ : (Z.map key).Perm K) :
      ((sideSlots c Z).map Prod.fst).Perm π := by
    apply List.Perm.trans _ hπ.symm
    simpa only [side, sideSlots, List.filter_map, List.map_map, Function.comp_def, key] using
      ((hZ.filter fun a => a.2 == c).map Prod.fst)
  have hcov : ∀ a ∈ sideSlots c A, ∀ b ∈ sideSlots c B, overlap a.1 b.1 ≤ a.2.2 + b.2.2 := by
    intro a ha' b hb'
    obtain ⟨ham, hca⟩ := List.mem_filter.mp ha'
    obtain ⟨hbm, hcb⟩ := List.mem_filter.mp hb'
    exact hc _ ham _ hbm (by simp only [beq_iff_eq] at hca hcb; rw [hca, hcb])
  have hpath := path_paid π _ _ (hs ha) (hs hb) hcov [] 0 (fun b _ => by simp [overlap_nil_left])
  have hle : pathOv π ≤ pathOv ([] :: π) := by cases π <;> simp [pathOv, overlap_nil_left]
  omega

private theorem accounts_bound {S : List (List α)} (hnd : S.Nodup) (hf : SubstringFree S)
    {K : List (Piece α)} (hp : (K.map state).Perm (tagged (fun _ => false) S))
    {r : List α} (h : Account K r) (x : List α) (hx : IsSuperstring x S) :
    r.length ≤ 4 * x.length := by
  obtain ⟨T, k, ht, hb, hnum⟩ := h.certificate
  have hwords : (K.map Prod.fst).Perm S := by
    simpa [tagged, state, Function.comp_def] using hp.map Prod.fst
  have clean : ∀ a ∈ K, a.2 ≠ .cut := by
    intro a ha hcut
    have := hp.subset (List.mem_map_of_mem (f := state) ha)
    simp [state, tagged, hcut] at this
  have he (U : List (Piece α)) (hu : ∀ a ∈ U, a.2 ≠ .cut) : keys false U = keys true U := by
    induction U with
    | nil => rfl
    | cons a U ih =>
      obtain ⟨w,c⟩ := a
      have hc := hu _ List.mem_cons_self
      have he' := ih fun a ha => hu a (List.mem_cons_of_mem _ ha)
      change ends false w c ++ keys false U = ends true w c ++ keys true U
      rw [he']; cases c <;> first | rfl | exact absurd rfl hc
  obtain ⟨A, B, ha, hb', hc, hk⟩ := hb.witness
  rw [he _ clean] at hb'
  have hbound (c : Bool) := by
    have hs := side_sub K c
    have hsub := fun {a} (ha' : a ∈ side c (keys true K)) => hwords.subset (hs.subset ha')
    exact side_bound ha hb' hc c (hwords.nodup_iff.mpr hnd |>.sublist hs)
      (fun a ha b hb => hf a (hsub ha) b (hsub hb)) (fun a ha => hx a (hsub ha))
  have hl := hbound false
  have hr := hbound true
  have hmass := side_mass K
  have hfees (Z : List (Slot α)) : fees (sideSlots false Z) + fees (sideSlots true Z) = fees Z := by
    simpa [fees, sideSlots] using List.sum_map_filter_add_sum_map_filter_not
      (fun a : Slot α => a.2.1 = false) (fun a => a.2.2) Z
  have hA := hfees A
  have hB := hfees B
  have hm : (middle K).Sublist (K.map Prod.fst) := (List.filter_sublist ..).map _
  have hsub := fun {a} (ha' : a ∈ middle K) => hwords.subset (hm.subset ha')
  have hT := ht _ (List.Perm.refl _) []
  rw [List.append_nil] at hT
  obtain ⟨hw, hpack⟩ := wt_le_length hT ((hwords.nodup_iff.mpr hnd).sublist hm)
    (fun a ha b hb => hf a (hsub ha) b (hsub hb)) (fun a ha => hx a (hsub ha))
  have hid : wt T + backs T = tlen T := (tlen_eq_wt_add T).symm
  omega

-- A greedy run has no empty starting list; the nonemptiness premise is part of the statement.
set_option linter.unusedVariables false in
/-- **GREEDY is a 4-approximation** (Blum, Jiang, Li, Tromp and Yannakakis 1994, Theorem 12):
for a nonempty, substring-free list `S` of strings without repetition, every result `r` of a run
of GREEDY on `S` is a common superstring of `S` of length at most `4 OPT(S)`.

Source: Blum, Jiang, Li, Tromp and Yannakakis (1994), Theorem 12. -/
@[nolint unusedArguments]
public theorem greedy_le_four_opt (S : List (List α)) (hne : S ≠ []) (hnd : S.Nodup)
    (hfree : SubstringFree S) (r : List α) (hr : GreedyReaches S r) :
    IsSuperstring r S ∧ r.length ≤ 4 * optLength S := by
  have h := traced hr (fun _ => false) hnd hfree
  obtain ⟨K, hp, hK⟩ := account_of_trace h
  obtain ⟨x, hx, hlen⟩ := exists_opt S
  exact ⟨greedy_infix hr, hlen ▸ accounts_bound hnd hfree hp hK x hx⟩

end WantedExt.Biology.ComputationalBiology.ShortestSuperstringGreedyWanted
