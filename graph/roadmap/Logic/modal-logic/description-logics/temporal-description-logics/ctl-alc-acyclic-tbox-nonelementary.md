# Branching-time ALC with rigid roles is decidable but nonelementary over acyclic TBoxes

For full $\mathrm{CTL}_{\mathcal{ALC}}$ with rigid roles, concept satisfiability relative to an acyclic TBox is decidable, but admits no elementary-time decision algorithm. The same statements hold when the TBox is fixed to be empty. The setting of the source also permits [rigid concept names](ctl-dl-interpretation.md), whose extensions are constant across the time tree.

## Depends on

- [Concepts of branching-time ALC and EL](ctl-dl-concept.md)
- [Temporal interpretations for branching-time ALC](ctl-dl-interpretation.md)
- [TBox semantics and root satisfiability](ctl-dl-tbox.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Deterministic time classes on multi-tape machines](../../../../TheoryOfComputation/complexity-classes/time-and-space-classes-on-multi-tape-machines/dtime.md)

## Proof depends on

None.

## Expansion

The upper bound uses a variant of the quasimodel construction for many-dimensional modal logics. The lower bound uses the nonelementary satisfiability bounds for the [product logics](../../undecidable-modal-logics/products-of-modal-logics/products-and-commutators-of-modal-logics.md) $\mathbf{S4}\times\mathbf K$ and $\mathbf K\times\mathbf K$, corresponding in the paper to the fragments with only $\mathsf{EF}$ and only $\mathsf{EX}$, respectively. A further expansion should identify the quasimodel existence and decision results and link the product lower bounds and the translations used for the lower bound. It should also link a definition of elementary time bounds, which no page yet gives: membership in $\mathrm{DTIME}$ of a $k$-fold exponential for some fixed $k$.

## Sources

- V. Gutiérrez-Basulto, J. C. Jung and T. Schneider, “Lightweight Temporal Description Logics with Rigid Roles and Restricted TBoxes,” *IJCAI 2015*, pp. 3015–3021, [proceedings PDF](https://ijcai.org/proceedings/2015/0426.pdf), pp. 3015–3016 (§1, discussion of the bounds, and Table 1), p. 3016 (§2, rigid concepts and roles, acyclic TBoxes and root satisfiability), and pp. 3016–3017 (§3, Theorem 1 and the paragraph preceding it).
