/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.BagOrder

/-!
# Strict queue layouts from anchored layer bags

## References

* [V. Wiechert, *On the Queue-Number of Graphs with Bounded Tree-Width*
  (§3)][wiechert2017queuenumber].
-/

namespace PlanarQueueNumber

open SimpleGraph

private theorem local_mono {V B : Type*} {G : SimpleGraph V} {part : V → B} {k : ℕ}
    (Q : BagQueues G part k) {u v x y : V} (huv : part u = part v) (hux : part u = part x)
    (huy : part u = part y) (e : G.Adj u v) (e' : G.Adj x y)
    (hx : Q.pos x < Q.pos y) (h : Q.pos u < Q.pos x) (hc : Q.col u v = Q.col x y) : Q.pos v < Q.pos
      y := by
  rcases lt_trichotomy (Q.pos v) (Q.pos y) with hh | hh | hh
  · exact hh
  · obtain rfl := Q.inj (huv.symm.trans huy) hh
    exact (Q.right hux huv e e' h hx hc).elim
  · exact (Q.nest hux huy huv e e' h hx hh hc).elim

/-- **Queue layout from anchored bags.** Suppose a finite graph is partitioned into layered bags
with parent anchors. Strict $k$-queue layouts within the bags give a strict $(2k+1)$-queue layout
of the whole graph. The extra blocks color edges between bags.

Source: [V. Wiechert, *On the Queue-Number of Graphs with Bounded Tree-Width*
(§3, proof of Theorem 7, interbag coloring)][wiechert2017queuenumber]. -/
public noncomputable def queuesOfAnchors {V B : Type*} [Fintype V] [Fintype B] {G : SimpleGraph V}
    {k : ℕ} {depth : V → ℕ} {part : V → B} (Q : BagQueues G part k) (A : BagAnchors G depth part Q)
      :
    StrictQueues G (2*k+1) := by
  classical
  let O := BagOrder.make depth part Q.pos A.anchor Q.inj
  let a v := A.anchor (part v)
  let col u v := if depth u = depth v then Q.col u v else if u = a v then 2*k else k + Q.col u (a v)
  have nonanchor {u v : V} (e : G.Adj u v) (hL : depth u < depth v) (hn : u ≠ a v) :
      Q.pos u < Q.pos (a v) ∧ Q.col u (a v) < k := by
    obtain ⟨_,hp,hp',ha⟩ := A.lower e hL
    have hlt := lt_of_le_of_ne hp' (fun he => hn (Q.inj hp.symm he))
    exact ⟨hlt,Q.bound hp.symm (ha hn) hlt⟩
  have low {u v : V} (e : G.Adj u v) (hL : depth u = depth v) (huv : O.pos u < O.pos v) : col u v <
    k := by
    rw [show col u v = Q.col u v by simp [col,hL]]
    exact Q.bound (A.same e hL) e ((O.within hL (A.same e hL)).mp huv)
  have high {u v : V} (hL : depth u ≠ depth v) : k ≤ col u v := by
    simp only [col, hL, ite_false]; split <;> omega
  have mono {u v x y : V} (e : G.Adj u v) (e' : G.Adj x y) (huv : O.pos u < O.pos v)
      (hxy : O.pos x < O.pos y) (hux : O.pos u < O.pos x) (heq : col u v = col x y) : O.pos v <
        O.pos y := by
    have duv := O.nondec huv
    have dxy := O.nondec hxy
    have dux := O.nondec hux
    by_cases ds : depth u = depth v
    · have ds' : depth x = depth y := by
        by_contra hn
        have h₁ := low e ds huv; have h₂ := high (u := x) (v := y) hn; omega
      by_cases d : depth u = depth x
      · have b₁ := A.same e ds
        have b₂ := A.same e' ds'
        by_cases hb : part u = part x
        · have hlocal := local_mono Q b₁ hb (hb.trans b₂) e e'
            ((O.within ds' b₂).mp hxy) ((O.within d hb).mp hux) (by simpa only [col,ds,ds',
              ite_true] using heq)
          exact (O.within (by omega) (b₁.symm.trans (hb.trans b₂))).mpr hlocal
        · exact O.blocks d ds.symm ds'.symm b₁.symm b₂.symm hb hux
      · exact O.before (by omega)
    · have ds' : depth x ≠ depth y := by
        intro hs
        have h₁ := high (u := u) (v := v) ds; have h₂ := low e' hs hxy; omega
      have hL := lt_of_le_of_ne duv ds
      have hL' := lt_of_le_of_ne dxy ds'
      have span := A.span e; have span' := A.span e'
      obtain ⟨da,ba,_,ha⟩ := A.lower e hL
      obtain ⟨da',ba',_,ha'⟩ := A.lower e' hL'
      change depth (a v) = depth u at da; change depth (a y) = depth x at da'
      change part (a v) = part u at ba; change part (a y) = part x at ba'
      have mixed : (if u = a v then 2*k else k+Q.col u (a v)) =
          (if x = a y then 2*k else k+Q.col x (a y)) := by
            simpa only [col,ds,ds',ite_false] using heq
      apply O.children (x := v) (y := y) (show depth v = depth (a v)+1 by omega)
        (show depth y = depth (a y)+1 by omega)
      change O.pos (a v) < O.pos (a y)
      by_cases d : depth u = depth x
      · by_cases hb : part u = part x
        · by_cases hv : u = a v <;> by_cases hy : x = a y
          · exact hv ▸ hy ▸ hux
          · have hh := (nonanchor e' hL' hy).2
            rw [ite_eq_left hv,ite_eq_right hy] at mixed; omega
          · have hh := (nonanchor e hL hv).2
            rw [ite_eq_right hv,ite_eq_left hy] at mixed; omega
          · have equal : Q.col u (a v) = Q.col x (a y) := by
              simpa only [ite_eq_right hv,ite_eq_right hy,Nat.add_right_inj] using mixed
            apply (O.within (da.trans (d.trans da'.symm)) (ba.trans (hb.trans ba'.symm))).mpr
            exact local_mono Q ba.symm hb (hb.trans ba'.symm) (ha hv) (ha' hy)
              (nonanchor e' hL' hy).1 ((O.within d hb).mp hux) equal
        · exact O.blocks d da da' ba ba' hb hux
      · exact O.before (by omega)
  refine ⟨O.pos,col,O.inj,?_,?_,?_⟩
  · intro u v e huv
    by_cases ds : depth u = depth v
    · have hh := low e ds huv; omega
    · have hL := lt_of_le_of_ne (O.nondec huv) ds
      by_cases hv : u = a v
      · dsimp only [col]; rw [ite_eq_right ds,ite_eq_left hv]; omega
      · have hh := (nonanchor e hL hv).2
        simp only [col,ds,hv,ite_false]; omega
  · intro u x y v e e' hux hxy hyv heq
    exact (mono e e' (hux.trans (hxy.trans hyv)) hxy hux heq).not_gt hyv
  · intro u x v e e' hux hxv heq
    exact lt_irrefl _ (mono e e' (hux.trans hxv) hxv hux heq)

end PlanarQueueNumber
