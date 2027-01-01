/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Unfold
import Mathlib.Data.Fintype.Order

/-!
# Sewing ranked fragments of a contour

Root each old tree at its side leading to a lower rank, if it has one.
The rank then orders the trees, while the new depths order their blocks.
An excursion into unmarked blocks returns to the next corner without
changing the order of the ports.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.ContourTransfer

open Equiv Perm Orbit

variable {B K J : Type}

/-- Join closed fragments at ports and attach unmarked trees to unused sides. -/
def Joined (s : Seams B) (mark : J → B × Fin 4) (order : Equiv.Perm J)
    (c : Seams B) (active : B → Prop) (stub : K → B × Fin 4) (mate hop : K → K)
    (tag : J → K) (rank : B → ℕ) : Prop :=
  c.Forest ∧ Function.Injective stub ∧ Function.Injective tag ∧ mark = stub ∘ tag ∧
  (∀ x, ¬active x.1 → c.across x = x) ∧
  (∀ k, active (stub k).1 ∧ c.across (stub k) = stub k ∧ s.across (stub k) = stub (mate k)) ∧
  (∀ x, c.across x ≠ x → s.across x = c.across x) ∧
  (∀ x, active x.1 → active (s.across x).1 → x ∉ Set.range stub → s.across x = c.across x) ∧
  (∀ x, rank (c.across x).1 = rank x.1) ∧
  (∀ x, s.across x ≠ c.across x → rank x.1 ≠ rank (s.across x).1) ∧
  (∀ x y, c.contour.SameCycle x y → rank (s.across x).1 < rank x.1 →
    rank (s.across y).1 < rank y.1 → x = y) ∧
  (∀ b, ¬active b → ∃ d, rank (s.across (b,d)).1 < rank b) ∧
  (∀ x, active x.1 → ¬active (s.across x).1 → rank x.1 < rank (s.across x).1) ∧
  (∀ x, active x.1 → ∃ k, Orbit.ToMark c.contour stub k x) ∧
  (∀ k, Orbit.ToMark c.contour stub (hop k) (c.contour (stub (mate k)))) ∧
  (∀ k, ∃ j, Orbit.ToMark hop tag j k) ∧
  ∀ j, Orbit.ToMark hop tag (order j) (hop (tag j))

-- Move the root one edge at a time, lowering the new root below every other block.
private theorem reroot (c : Seams B) (forest : c.Forest) (b : B) :
    ∃ (depth : B → ℕ) (parent : B → Fin 4), ∀ x : B × Fin 4,
      x.1 = b ∨ x.2 ≠ parent x.1 → c.across x ≠ x → depth x.1 < depth (c.across x).1 := by
  classical
  obtain ⟨level, up, rise⟩ := forest
  have parent (x) (used : c.across x ≠ x) (le : level (c.across x).1 ≤ level x.1) :
      x.2 = up x.1 := by_contra fun h => le.not_gt (rise x.1 x.2 h used)
  have back (x) (used : c.across x ≠ x) : c.across (c.across x) ≠ c.across x := by
    rw [c.invol x]; exact Ne.symm used
  have loopless (x) (used : c.across x ≠ x) : (c.across x).1 ≠ x.1 := by
    intro e
    apply used
    refine Prod.ext e ?_
    rw [parent _ (back x used) (by rw [c.invol, e]), e, parent x used (by rw [e])]
  induction b using (measure level).wf.induction with
  | h b ih =>
    have prepare : ∃ (f : B → ℕ) (p : B → Fin 4), ∀ x : B × Fin 4, x.1 ≠ b →
        x.2 ≠ p x.1 → c.across x ≠ x → f x.1 < f (c.across x).1 ∧ (c.across x).1 ≠ b := by
      by_cases low : ∃ d, level (c.across (b, d)).1 < level b
      · obtain ⟨d, hd⟩ := low
        let y := c.across (b, d)
        obtain ⟨f, p, tree⟩ := ih y.1 hd
        have rev : c.across y = (b, d) := c.invol _
        have used : y ≠ (b, d) := fun e => hd.ne (congrArg (level ∘ Prod.fst) e)
        have lt := tree y (.inl rfl) (back _ used)
        rw [rev] at lt
        refine ⟨f, fun a => if a = y.1 then y.2 else p a, fun x _ side hx => ?_⟩
        have less := tree x (or_iff_not_imp_left.mpr fun ne => by simpa [ne] using side) hx
        refine ⟨less, fun eq => ?_⟩
        have down (z) (hz : c.across z ≠ z) (hl : f (c.across z).1 < f z.1) : z.2 = p z.1 :=
          by_contra fun ne => hl.not_gt (tree _ (.inr ne) hz)
        have e := down _ (back x hx) (by rw [c.invol]; exact less)
        rw [eq] at e
        have same : c.across x = (b, d) := Prod.ext eq (e.trans (down _ used lt).symm)
        have : x = y := c.invol.injective (same.trans rev.symm)
        simp [this] at side
      refine ⟨level, up, fun x _ ne hx => ?_⟩
      have lt := rise x.1 x.2 ne hx
      refine ⟨lt, fun eq => low ⟨(c.across x).2, ?_⟩⟩
      rw [← eq, Prod.mk.eta, c.invol]
      exact lt
    obtain ⟨f, p, hp⟩ := prepare
    refine ⟨fun a => if a = b then 0 else f a + 1, p, fun x side used => ?_⟩
    by_cases e : x.1 = b
    · simp [e, show (c.across x).1 ≠ b from e ▸ loopless x used]
    obtain ⟨lt, ne⟩ := hp x e (side.resolve_left e) used
    simpa [e, ne] using lt

-- A whole old component uses one choice of root and one system of local depths.
private theorem rankedForest [Finite B] (s c : Seams B) (rank : B → ℕ) (forest : c.Forest)
    (flat : ∀ x, rank (c.across x).1 = rank x.1)
    (change : ∀ x, s.across x ≠ c.across x → rank x.1 ≠ rank (s.across x).1)
    (single : ∀ x y, c.contour.SameCycle x y → rank (s.across x).1 < rank x.1 →
      rank (s.across y).1 < rank y.1 → x = y) : s.Forest := by
  classical
  let component (b : B) : {A : Set (B × Fin 4) // A.Nonempty} :=
    ⟨{x | c.contour.SameCycle (b, 0) x}, (b, 0), SameCycle.rfl⟩
  let down (x : B × Fin 4) := rank (s.across x).1 < rank x.1
  let pick (A : {A : Set (B × Fin 4) // A.Nonempty}) :=
    if h : ∃ x ∈ A.val, down x then h.choose else A.property.some
  let root (b) := pick (component b)
  have chosen (b d) (hd : down (b, d)) : root b = (b, d) := by
    have ex : ∃ x ∈ (component b).val, down x := ⟨(b, d), c.corners forest b 0 d, hd⟩
    unfold root pick
    rw [dite_eq_left ex]
    exact single _ _ ((show c.contour.SameCycle (b, 0) ex.choose from ex.choose_spec.1).symm.trans
      (c.corners forest b 0 d)) ex.choose_spec.2 hd
  have along (b d) : root (c.across (b, d)).1 = root b := by
    have step : c.contour.SameCycle (b, 0) ((c.across (b, d)).1, 0) :=
      (c.corners forest b 0 d).apply_right.trans (c.corners forest _ _ _)
    apply congrArg pick
    exact Subtype.ext (Set.ext fun _ => ⟨step.trans, step.symm.trans⟩)
  choose depth parent tree using reroot c forest
  let localDepth (b) := depth (root b).1 b
  obtain ⟨m, bound⟩ := Finite.exists_le localDepth
  let side (b) := if b = (root b).1 then (root b).2 else parent (root b).1 b
  refine ⟨fun b => rank b * (m + 1) + localDepth b, side, fun b d ne used => ?_⟩
  by_cases same : s.across (b, d) = c.across (b, d)
  · dsimp only
    rw [same, flat, Nat.add_lt_add_iff_left]
    change depth (root b).1 b < depth (root (c.across (b, d)).1).1 (c.across (b, d)).1
    rw [along]
    apply tree _ (b, d) _ (same ▸ used)
    exact or_iff_not_imp_left.mpr fun h => by simpa [side, h] using ne
  rcases lt_or_gt_of_ne (change _ same) with lt | lt
  · have le := Nat.mul_le_mul_right (m + 1) (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at le
    have := bound b
    dsimp only at le ⊢
    omega
  exact (ne (by simp [side, chosen b d lt])).elim

-- Work back from the exit of a blank block. Each other side is either
-- unused or starts an excursion through a blank block of higher rank.
private theorem excursion [Finite B] (s : Seams B) (active : B → Prop)
    (stub : K → B × Fin 4) (rank : B → ℕ) (ports : ∀ k, active (stub k).1)
    (child : ∀ b d e, ¬active b → rank (s.across (b, d)).1 < rank b → e ≠ d →
      s.across (b, e) ≠ (b, e) → ¬active (s.across (b, e)).1 ∧ rank b < rank (s.across (b, e)).1)
    (k : K) (b : B) (d : Fin 4) (blank : ¬active b) (lower : rank (s.across (b, d)).1 < rank b)
    (exit : ToMark s.contour stub k (s.contour (b, d))) :
    ∀ e, ToMark s.contour stub k (b, e) := by
  let above (a b : B) := rank b < rank a
  have : IsTrans B above := ⟨fun _ _ _ h g => lt_trans g h⟩
  have : Std.Irrefl above := ⟨fun _ => lt_irrefl _⟩
  induction b using (Finite.wellFounded_of_trans_of_irrefl above).induction generalizing d with
  | h b ih =>
    have free (e : Fin 4) (j) : (b, e) ≠ stub j := fun h => blank (by
      rw [show b = (stub j).1 from congrArg Prod.fst h]; exact ports j)
    have turn (x) : s.contour x = ((s.across x).1, (s.across x).2 + 1) := by
      change ((s.across x).1, finRotate 4 (s.across x).2) = _
      rw [finRotate_apply]
    let reach (e) := ToMark s.contour stub k (b, e)
    have start : reach d := .step (free d) exit
    have prev (e) (he : reach (e + 1)) : reach e := by
      by_cases eq : e = d
      · rwa [eq]
      refine .step (free e) ?_
      rw [turn]
      by_cases fixed : s.across (b, e) = (b, e)
      · rw [fixed]; exact he
      obtain ⟨off, lt⟩ := child b d e blank lower eq fixed
      apply ih _ lt _ off
      · rw [Prod.mk.eta, s.invol]; exact lt
      · rw [Prod.mk.eta, turn, s.invol]; exact he
    have four := (by decide : ∀ i : Fin 4, i + 1 + 1 + 1 + 1 = i) d
    have h₃ := prev (d + 1 + 1 + 1) (by rwa [four])
    have h₂ := prev (d + 1 + 1) h₃
    intro e
    rcases (by decide : ∀ i j : Fin 4, j = i ∨ j = i + 1 ∨ j = i + 1 + 1 ∨ j = i + 1 + 1 + 1)
        d e with rfl | rfl | rfl | rfl
    · exact start
    · exact prev _ h₂
    · exact h₂
    · exact h₃

-- Minimize the distance to a mark over all four starting corners of a block.
private theorem rooted [Finite B] (s : Seams B) (mark : J → B × Fin 4)
    (cover : ∀ x, ∃ j, ToMark s.contour mark j x) : s.Rooted mark := by
  classical
  have reach (b : B) : ∃ n : ℕ, ∃ d j, (s.contour ^ n) (b, d) = mark j := by
    obtain ⟨j, hit⟩ := cover (b, 0)
    obtain ⟨n, eq⟩ := hit.same.exists_nat_pow_eq
    exact ⟨n, 0, j, eq⟩
  refine ⟨fun b => Nat.find (reach b), fun b => ?_⟩
  obtain ⟨d, j, eq⟩ := Nat.find_spec (reach b)
  dsimp only
  generalize steps : Nat.find (reach b) = n at eq ⊢
  cases n with
  | zero => exact .inl ⟨j, congrArg Prod.fst eq.symm⟩
  | succ n =>
    rw [pow_succ, Perm.mul_apply] at eq
    exact .inr ⟨d, Nat.lt_succ_of_le (Nat.find_min' (reach _) ⟨(s.contour (b, d)).2, j, eq⟩)⟩

-- Follow the port itinerary until the first tagged port, expanding each hop.
private theorem compress [Finite B] (s : Seams B) (stub : K → B × Fin 4) (hop : K → K)
    (tag : J → K) (order : Perm J) (inj : Function.Injective stub) (tags : Function.Injective tag)
    (cover : ∀ x, ∃ k, ToMark s.contour stub k x)
    (paths : ∀ k, ToMark s.contour stub (hop k) (s.contour (stub k)))
    (hits : ∀ k, ∃ j, ToMark hop tag j k) (next : ∀ j, ToMark hop tag (order j) (hop (tag j))) :
    s.Rooted (stub ∘ tag) ∧ Nonempty (OrderLabels s.contour (stub ∘ tag) order) := by
  have chain {j k} (walk : ToMark hop tag j k) :
      ∀ {x}, ToMark s.contour stub k x → ToMark s.contour (stub ∘ tag) j x := by
    have expand {a} (last : ToMark s.contour (stub ∘ tag) j (stub a))
        {x} (path : ToMark s.contour stub a x) : ToMark s.contour (stub ∘ tag) j x := by
      induction path with
      | here => exact last
      | step away _ ih => exact .step (fun i => away (tag i)) ih
    induction walk with
    | here => exact fun path => expand .here path
    | @step a away _ ih =>
      exact fun path => expand (.step (fun i e => away i (inj e)) (ih (paths a))) path
  have all (x) : ∃ j, ToMark s.contour (stub ∘ tag) j x := by
    obtain ⟨k, hk⟩ := cover x
    obtain ⟨j, hj⟩ := hits k
    exact ⟨j, chain hj hk⟩
  refine ⟨rooted s _ all, ?_⟩
  choose label hit using all
  have unique := inj.comp tags
  refine ⟨⟨label, ?_, ?_, ?_⟩⟩
  · exact fun j => (hit _).unique unique .here
  · exact fun j => (hit _).unique unique (chain (next j) (paths (tag j)))
  exact fun x away => (ToMark.step away (hit _)).unique unique (hit x)

/-- A ranked joining of the fragments yields the rooted forest with the required first returns. -/
theorem glue [Finite B] (s : Seams B) (mark : J → B × Fin 4) (order : Equiv.Perm J)
    (c : Seams B) (active : B → Prop) (stub : K → B × Fin 4) (mate hop : K → K)
    (tag : J → K) (rank : B → ℕ) (h : Joined s mark order c active stub mate hop tag rank) :
    s.Forest ∧ s.Rooted mark ∧ Nonempty (Orbit.OrderLabels s.contour mark order) := by
  obtain ⟨forest, inj, tags, rfl, fixed, ports, keep, sew, flat, changed, single, lower,
    higher, cover, paths, hits, next⟩ := h
  refine ⟨rankedForest s c rank forest flat changed single, ?_⟩
  have child (b d e) (off : ¬active b) (lt : rank (s.across (b, d)).1 < rank b)
      (ne : e ≠ d) (used : s.across (b, e) ≠ (b, e)) :
      ¬active (s.across (b, e)).1 ∧ rank b < rank (s.across (b, e)).1 := by
    have diff := changed (b, e) (by rw [fixed _ off]; exact used)
    rcases lt_or_gt_of_ne diff with up | down
    · refine ⟨fun ha => up.not_gt ?_, up⟩
      have back := higher _ ha (by rw [s.invol]; exact off)
      rwa [s.invol] at back
    exact (ne (congrArg Prod.snd (single _ _ (c.corners forest b e d) down lt))).elim
  have blank := excursion s active stub rank (fun k => (ports k).1) child
  have redirect (x y) (e : s.across x = c.across y) : s.contour x = c.contour y :=
    congrArg (fun z : B × Fin 4 => (z.1, finRotate 4 z.2)) e
  have inside (x) (hx : active x.1) : active (c.contour x).1 := by
    change active (c.across x).1
    by_contra off
    have eq := fixed (c.across x) off
    rw [c.invol] at eq
    exact off (eq ▸ hx)
  have lift {k x} (path : ToMark c.contour stub k x) (hx : active x.1) :
      ToMark s.contour stub k x := by
    induction path with
    | here => exact .here
    | @step x away _ ih =>
      have rest := ih (inside x hx)
      refine .step away ?_
      by_cases same : s.across x = c.across x
      · rwa [redirect _ _ same]
      have off : ¬active (s.across x).1 := fun ha => same (sew _ hx ha (by
        rintro ⟨k, e⟩; exact away k e.symm))
      have free : c.across x = x := by_contra fun h => same (keep _ h)
      have down : rank (s.across (s.across x)).1 < rank (s.across x).1 := by
        rw [s.invol]; exact higher _ hx off
      have eq := redirect (s.across x) x ((s.invol x).trans free.symm)
      exact blank k _ _ off down (eq.symm ▸ rest) (s.contour x).2
  apply compress s stub hop tag order inj tags _ _ hits next
  · intro x
    induction x using (measure (fun y : B × Fin 4 => rank y.1)).wf.induction with
    | h x ih =>
      by_cases hx : active x.1
      · obtain ⟨k, hk⟩ := cover x hx
        exact ⟨k, lift hk hx⟩
      obtain ⟨d, hd⟩ := lower x.1 hx
      obtain ⟨k, hk⟩ := ih (s.contour (x.1, d)) hd
      exact ⟨k, blank k x.1 d hx hd hk x.2⟩
  intro k
  rw [redirect _ _ ((ports k).2.2.trans (ports (mate k)).2.1.symm)]
  exact lift (paths k) (inside _ (ports (mate k)).1)

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.ContourTransfer
