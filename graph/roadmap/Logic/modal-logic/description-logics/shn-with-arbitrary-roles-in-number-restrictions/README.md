# SHN with arbitrary roles in number restrictions

The description logic SHN extends ALC by transitive roles, role hierarchies and unqualified number restrictions, which it allows only on simple roles, those that are neither transitive nor have a transitive sub-role. Allowing number restrictions on arbitrary roles gives the logic SHN⁺, in which concept satisfiability with respect to a terminology and a role hierarchy is undecidable (Horrocks, Sattler and Tobies). The proof reduces the domino problem of the quadrant, adapting a construction of Baader and Sattler: two horizontal and two vertical roles alternate in the grid, and an upper bound of three on the successors along a transitive super-role of each pair of a horizontal and a vertical role makes the horizontal-then-vertical and vertical-then-horizontal successors of each point coincide.

The source leaves open whether the corresponding extension of SHIF, with functional restrictions on arbitrary roles, is decidable.

- [Role hierarchies and the sub-role relation of SHN](role-hierarchies.md)
- [Simple roles](simple-roles.md)
- [SHN⁺ and SHN concepts](shn-plus-concepts.md)
- [Interpretations of SHN⁺ concepts](shn-plus-interpretations.md)
- [Terminologies of SHN⁺ concepts](shn-plus-terminologies.md)
- [Satisfiability of SHN⁺ concepts with respect to a terminology and a role hierarchy](shn-plus-satisfiability.md)
- [The domino problem reduces to SHN⁺ satisfiability with respect to terminologies and role hierarchies](domino-problem-reduces-to-shn-plus-satisfiability.md)
- [Satisfiability of SHN⁺ concepts with respect to terminologies and role hierarchies is undecidable](shn-plus-satisfiability-is-undecidable.md)

## Sources

I. Horrocks, U. Sattler and S. Tobies, "Practical reasoning for very expressive description logics", *Logic Journal of the IGPL* 8(3):239–263, 2000, doi:[10.1093/jigpal/8.3.239](https://doi.org/10.1093/jigpal/8.3.239); read in the journal's typeset PDF as archived by the Internet Archive ([snapshot of July 2017](https://web.archive.org/web/20170706031542/http://jigpal.oxfordjournals.org/content/8/3/239.full.pdf)), whose page numbers are used: Section 2, pp. 240–242 (Definitions 2.1 and 2.2, Figure 1 and Lemma 2.3), and Section 5, pp. 252–253 ("The undecidability of unrestricted SHN"). The preprint [arXiv:cs/0005013v1](https://arxiv.org/abs/cs/0005013v1) numbers its definitions and sections in the same way and has Section 5 on its pp. 17–18.
