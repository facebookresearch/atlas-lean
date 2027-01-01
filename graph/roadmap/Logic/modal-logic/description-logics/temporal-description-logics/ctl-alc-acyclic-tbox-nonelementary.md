# Branching-time ALC with rigid roles is decidable but nonelementary over acyclic TBoxes

For full $\mathrm{CTL}_{\mathcal{ALC}}$ with rigid roles, concept satisfiability relative to an acyclic TBox is decidable, but admits no elementary-time decision algorithm. The same statements hold when the TBox is fixed to be empty. The setting of the source also permits [rigid concept names](ctl-dl-interpretation.md), whose extensions are constant across the time tree.

## Depends on

- [Concepts of branching-time ALC and EL](ctl-dl-concept.md)
- [Temporal interpretations for branching-time ALC](ctl-dl-interpretation.md)
- [TBox semantics and root satisfiability](ctl-dl-tbox.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Deterministic time classes on multi-tape machines](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/dtime.md)

## Proof depends on


- [Eventuality-only branching-time ALC with rigid roles is nonelementary over the empty TBox](ctl-alc-ef-empty-tbox-nonelementary.md)
- [Next-only branching-time ALC with rigid roles is nonelementary over the empty TBox](ctl-alc-ex-empty-tbox-nonelementary.md)

## Expansion

The [eventuality-only](ctl-alc-ef-empty-tbox-nonelementary.md) and [next-only](ctl-alc-ex-empty-tbox-nonelementary.md) lower bounds give independent routes to nonelementary complexity: full branching-time $\mathcal{ALC}$ contains both fragments, and the empty TBox is acyclic. A full account of the lower bound needs the product satisfiability theorems, the translations to the two fragments, and a definition of elementary time. The decidability argument needs the quasimodel existence and decision results for acyclic TBoxes.

## Sources

- V. Gutiérrez-Basulto, J. C. Jung and T. Schneider, “Lightweight Temporal Description Logics with Rigid Roles and Restricted TBoxes,” *IJCAI 2015*, pp. 3015–3021, [proceedings PDF](https://ijcai.org/proceedings/2015/0426.pdf), pp. 3015–3016 (§1, discussion of the bounds, and Table 1), p. 3016 (§2, rigid concepts and roles, acyclic TBoxes and root satisfiability), and pp. 3016–3017 (§3, Theorem 1 and the paragraph preceding it).
