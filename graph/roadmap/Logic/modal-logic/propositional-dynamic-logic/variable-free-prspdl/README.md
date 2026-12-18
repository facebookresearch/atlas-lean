# Variable-free PRSPDL

PDL with parallel composition remains undecidable when the input formulas contain no propositional variables at all, only the constant ⊥. Rybakov and Shkatov state an embedding of PRSPDL over ∗-separated models into its variable-free fragment (their Theorem 3.9) and obtain the undecidability of the fragment (their Theorem 3.10) from it and from Balbiani and Tinchev's undecidability of PRSPDL.

- [∗-separated PRSPDL models](star-separated-prspdl-models.md)
- [Validity of storing-free PRSPDL formulas over ∗-separated models is Π¹₁-hard](storing-free-prspdl-validity-is-pi-1-1-hard.md)
- [The variable-free fragment of PRSPDL over ∗-separated models is undecidable](variable-free-prspdl-is-undecidable.md)

Balbiani and Tinchev reduce the recurring tiling problem of the quadrant to satisfiability of storing-free formulas in classes of ∗-separated frames, among them the class of all ∗-separated frames (Balbiani and Tinchev, Proposition 6.1 and its proof, pp. 28–30).

Rybakov and Shkatov also show that variable-free fragments do not lower complexity for regular PDL (EXPTIME-complete) or PDL with intersection (2EXPTIME-complete).

## Sources

M. Rybakov and D. Shkatov, "Complexity and expressivity of propositional dynamic logics with finitely many variables", *Logic Journal of the IGPL* 26(5):539–547, 2018, doi:[10.1093/jigpal/jzy014](https://doi.org/10.1093/jigpal/jzy014); read as [arXiv:1901.06407v1](https://arxiv.org/abs/1901.06407v1), whose page numbers are used: Section 2, pp. 3–5 (syntax and semantics), and Section 3, pp. 5–10 (the embeddings, Theorems 3.5 to 3.10).

P. Balbiani and T. Tinchev, "Definability and computability for PRSPDL", in R. Goré, B. Kooi and A. Kurucz (eds.), *Advances in Modal Logic* 10, College Publications, 2014, pp. 16–33, [PDF](http://www.aiml.net/volumes/volume10/Balbiani-Tinchev.pdf): Section 2, pp. 18–20 (syntax, frames and models), and Section 6, pp. 28–30 (Proposition 6.1 and its proof).
