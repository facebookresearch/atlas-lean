/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.ActionLogicOmegaCut

/-!
# Tests for cut admissibility in infinitary action logic

Concrete sequents test ordered insertion with products, both divisions, meets, joins,
finite star blocks, repeated antecedents, and empty-context boundaries.

Source: S. Kuznetsov, “Action Logic is Undecidable” (doi:10.1145/3445810). Page references are to
the [author's version](https://arxiv.org/abs/1912.11273v1).
-/

namespace MathlibExtTest.Logic.ActionLogicOmegaCut
open MathlibExt.ActionLogic
private abbrev p : Formula ℕ true := .var 0
private abbrev q : Formula ℕ true := .var 1
private abbrev x : Formula ℕ true := .var 2
private abbrev y : Formula ℕ true := .var 3
private theorem product : Derives .omega [p, q] (p.mul q) :=
  .mulR (s := .omega) (.ax (s := .omega) p) (.ax (s := .omega) q)
private theorem unit_product : Derives .omega [p] (p.mul .one) :=
  .mulR (s := .omega) (.ax (s := .omega) p) .oneR
private theorem framed {Q : List (Formula ℕ true)} {a} (d : Derives .omega Q a) :
    Derives .omega ([x] ++ Q ++ [y]) (x.mul (a.mul y)) := by
  simpa [List.append_assoc] using
    Derives.mulR (Derives.ax (s := .omega) x) (Derives.mulR d (Derives.ax (s := .omega) y))
example : Derives .omega [x, p, q, y] ((x.mul p).mul (q.mul y)) := by
  have left : Derives .omega [p, q] (p.mul q) := product
  have xp : Derives .omega [x, p] (x.mul p) :=
    .mulR (s := .omega) (.ax (s := .omega) x) (.ax (s := .omega) p)
  have qy : Derives .omega [q, y] (q.mul y) :=
    .mulR (s := .omega) (.ax (s := .omega) q) (.ax (s := .omega) y)
  have body : Derives .omega [x, p, q, y] ((x.mul p).mul (q.mul y)) := .mulR xp qy
  have right : Derives .omega [x, p.mul q, y] ((x.mul p).mul (q.mul y)) :=
    .mulL (s := .omega) (Γ := [x]) (Δ := [y]) body
  exact omega_cut (Γ := [x]) (Δ := [y]) left right
example : Derives .omega [x, p, q, y] (x.mul ((p.mul q).mul y)) := by
  have left : Derives .omega [q] (p.under (p.mul q)) := .underR product
  have right : Derives .omega [x, p, p.under (p.mul q), y] (x.mul ((p.mul q).mul y)) := by
    simpa using Derives.underL (s := .omega) (Γ := [x]) (Δ := [y])
      (a := p) (b := p.mul q) (Derives.ax (s := .omega) p)
      (framed (Derives.ax (s := .omega) (p.mul q)))
  exact omega_cut (Γ := [x, p]) (Δ := [y]) left right
example : Derives .omega [x, p, q, y] (x.mul ((p.mul q).mul y)) := by
  have left : Derives .omega [p] ((p.mul q).over q) := .overR product
  have right : Derives .omega [x, (p.mul q).over q, q, y] (x.mul ((p.mul q).mul y)) := by
    simpa using Derives.overL (s := .omega) (Γ := [x]) (Δ := [y])
      (a := q) (b := p.mul q) (Derives.ax (s := .omega) q)
      (framed (Derives.ax (s := .omega) (p.mul q)))
  exact omega_cut (Γ := [x]) (Δ := [q, y]) left right
example : Derives .omega [x, p, y] (x.mul (p.mul y)) := by
  have left : Derives .omega [p] (p.meet (p.mul .one)) :=
    .meetR (s := .omega) (.ax (s := .omega) p) unit_product
  have right : Derives .omega [p.meet (p.mul .one)] p :=
    .meetL₁ (s := .omega) (Γ := []) (.ax (s := .omega) p)
  exact omega_cut (Γ := [x]) (Δ := [y]) left (framed right)
example : Derives .omega [x, p, y] (x.mul ((p.mul .one).mul y)) := by
  have left : Derives .omega [p] (p.meet (p.mul .one)) :=
    .meetR (s := .omega) (.ax (s := .omega) p) unit_product
  have right : Derives .omega [p.meet (p.mul .one)] (p.mul .one) :=
    .meetL₂ (s := .omega) (Γ := []) (.ax (s := .omega) (p.mul .one))
  exact omega_cut (Γ := [x]) (Δ := [y]) left (framed right)
example : Derives .omega [x, p, y] (x.mul ((p.mul .one).mul y)) := by
  have left : Derives .omega [p] (p.join (p.mul .one)) :=
    .joinR₁ (s := .omega) (.ax (s := .omega) p)
  have right : Derives .omega [p.join (p.mul .one)] (p.mul .one) :=
    .joinL (s := .omega) (Γ := []) (Δ := [])
      (a := p) (b := p.mul .one) unit_product (.ax (s := .omega) (p.mul .one))
  exact omega_cut (Γ := [x]) (Δ := [y]) left (framed right)
example : Derives .omega [x, p, y] (x.mul ((p.mul .one).mul y)) := by
  have left : Derives .omega [p] ((p.mul .one).join p) :=
    .joinR₂ (s := .omega) (.ax (s := .omega) p)
  have right : Derives .omega [(p.mul .one).join p] (p.mul .one) :=
    .joinL (s := .omega) (Γ := []) (Δ := [])
      (a := p.mul .one) (b := p) (.ax (s := .omega) (p.mul .one)) unit_product
  exact omega_cut (Γ := [x]) (Δ := [y]) left (framed right)
private theorem star_embedding : Derives .omega [p.star] (p.mul .one).star := by
  apply Derives.omegaL (Γ := []) (Δ := [])
  intro n
  have block : Derives .omega [p] (p.mul .one) := unit_product
  have finite : Derives .omega (List.replicate n [p]).flatten (p.mul .one).star :=
    .omegaR (fun Q hQ => by simpa using (List.eq_of_mem_replicate hQ ▸ block))
  simpa using finite
example : Derives .omega [x, p, p, y] (x.mul ((p.mul .one).star.mul y)) := by
  have left : Derives .omega [p, p] p.star :=
    .omegaR (blocks := [[p], [p]]) (by simpa using Derives.ax (s := .omega) p)
  exact omega_cut (Γ := [x]) (Δ := [y]) left (framed star_embedding)
example : Derives .omega [x, y] (x.mul ((p.mul .one).star.mul y)) := by
  have left : Derives .omega [] p.star := .omegaR (blocks := []) (by simp)
  exact omega_cut (Γ := [x]) (Δ := [y]) left (framed star_embedding)
example : Derives .omega [x, p.star, y] (x.mul ((p.mul .one).star.mul y)) := by
  exact omega_cut (Γ := [x]) (Δ := [y]) star_embedding
    (framed (Derives.ax (s := .omega) ((p.mul .one).star)))
example : Derives .omega [x, p, q, y] (x.join ((p.mul q).join y)).star := by
  have left : Derives .omega [p, q] (p.mul q) := product
  have right : Derives .omega [x, p.mul q, y] (x.join ((p.mul q).join y)).star := by
    apply Derives.omegaR (blocks := [[x], [p.mul q], [y]])
    intro Q hQ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl | rfl
    · exact .joinR₁ (s := .omega) (.ax (s := .omega) x)
    · exact .joinR₂ (s := .omega) (.joinR₁ (s := .omega) (.ax (s := .omega) (p.mul q)))
    · exact .joinR₂ (s := .omega) (.joinR₂ (s := .omega) (.ax (s := .omega) y))
  exact omega_cut (Γ := [x]) (Δ := [y]) left right
example : Derives .omega [x, y] (x.mul y) := by
  have right : Derives .omega [x, .one, y] (x.mul y) :=
    .oneL (s := .omega) (Γ := [x]) (Δ := [y])
      (.mulR (s := .omega) (.ax (s := .omega) x) (.ax (s := .omega) y))
  exact omega_cut (Γ := [x]) (Δ := [y]) (Derives.oneR (s := .omega)) right
example : Derives .omega [p, q, y] ((p.mul q).mul y) := by
  have left : Derives .omega [p, q] (p.mul q) := product
  have right : Derives .omega [p.mul q, y] ((p.mul q).mul y) :=
    .mulR (s := .omega) (.ax (s := .omega) _) (.ax (s := .omega) y)
  exact omega_cut (Γ := []) (Δ := [y]) left right
example : Derives .omega [x, p, q] (x.mul (p.mul q)) := by
  have left : Derives .omega [p, q] (p.mul q) := product
  have right : Derives .omega [x, p.mul q] (x.mul (p.mul q)) :=
    .mulR (s := .omega) (.ax (s := .omega) x) (.ax (s := .omega) _)
  exact omega_cut (Γ := [x]) (Δ := []) left right
example : Derives .omega [p, q] ((p.mul q).mul .one) := by
  have left : Derives .omega [p, q] (p.mul q) := product
  have right : Derives .omega [p.mul q] ((p.mul q).mul .one) :=
    .mulR (s := .omega) (.ax (s := .omega) _) .oneR
  exact omega_cut (Γ := []) (Δ := []) left right
end MathlibExtTest.Logic.ActionLogicOmegaCut
