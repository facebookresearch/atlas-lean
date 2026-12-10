# Temporal DL-Lite

Temporal extensions of the description logic DL-Lite with full Booleans and number restrictions, interpreted over the integers, with global concept inclusions, assertions at given moments of time, local and rigid roles, and temporal operators on concepts and on roles. Artale, Kontchakov, Ryzhikov and Zakharyaschev show that satisfiability of knowledge bases becomes undecidable once roles may be temporalised by "some time" and "always" and concepts may use the next-time operator.

- [The temporal description logic $T_{\mathcal{US}}\textit{DL-Lite}^{\mathcal{N}}_{bool}$](temporal-dl-lite-language.md)
- [The temporal description logic $T^{\mathcal{R}}_{X}\textit{DL-Lite}^{\mathcal{N}}_{bool}$ with temporalised roles](temporalised-roles-with-next-time.md)
- [Knowledge bases of temporal DL-Lite and their satisfiability](temporal-dl-lite-knowledge-bases.md)
- [Satisfiability of $T^{\mathcal{R}}_{X}\textit{DL-Lite}^{\mathcal{N}}_{bool}$ knowledge bases is undecidable](temporalised-roles-with-next-time-is-undecidable.md)

The source attributes the undecidability to the interaction of functionality constraints on temporalised roles with the next-time operator and full Booleans on concepts. Its proof reduces the problem whether a finite set of tile types tiles the grid of pairs of natural numbers. Time gives one axis of the grid. Inclusions saying that no element has two distinct successors, or two distinct predecessors, along a role at any moments make that role injective across all moments, and inclusions with the next-time operator generate a chain of domain elements along it, the other axis. Columns of tiles are placed every k + 1 moments, with k the number of colours, and the moment at which a role arrow enters an element encodes the colour of its tile that must match the tile below.

Without temporalised roles, satisfiability of knowledge bases of the full language $T_{\mathcal{US}}\textit{DL-Lite}^{\mathcal{N}}_{bool}$, with until and since on concepts and rigid roles, is PSPACE-complete: "The satisfiability problem for $T_{\mathcal{US}}\textit{DL-Lite}^{\mathcal{N}}_{bool}$ KBs is PSPACE-complete." (Theorem 1, p. 245). With the next-time operator replaced by "some time" and "always" on concepts, satisfiability with temporalised roles is NP-complete (Theorem 6, p. 248).

## Sources

A. Artale, R. Kontchakov, V. Ryzhikov and M. Zakharyaschev, "Past and future of DL-Lite", *Proceedings of the Twenty-Fourth AAAI Conference on Artificial Intelligence (AAAI 2010)*, AAAI Press, pp. 243–248, 2010, doi:[10.1609/aaai.v24i1.7580](https://doi.org/10.1609/aaai.v24i1.7580); page numbers are those of the published version, and the open-access [author copy](http://titan.dcs.bbk.ac.uk/~roman/papers/aaai10-final.pdf) has the same wording in every passage cited here: the introduction, pp. 243–244, the section on the basic language with Theorem 1, p. 245, and the section "Logics with Temporalised Roles" with Theorems 5 and 6, pp. 247–248.
