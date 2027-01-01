# Query inseparability for ALC ontologies

Two description logic knowledge bases are query inseparable for a signature when every conjunctive query in that signature has the same certain answers over both, and two TBoxes are query inseparable when the knowledge bases they form with every ABox in a given signature that is consistent with both are. Botoeva, Lutz, Ryzhikov, Wolter and Zakharyaschev show that query entailment and inseparability for conjunctive queries and for rooted conjunctive queries are undecidable, already between an EL knowledge base or TBox and an ALC one, and for knowledge bases also for the full signature.

- [EL concepts](el-concepts.md)
- [ALC concept equivalences](alc-concept-equivalences.md)
- [EL TBoxes](el-tboxes.md)
- [Knowledge bases and their models](knowledge-bases-and-their-models.md)
- [Conjunctive queries and certain answers over knowledge bases](conjunctive-queries-and-certain-answers.md)
- [CQ and rCQ entailment and inseparability between knowledge bases](query-entailment-between-knowledge-bases.md)
- [CQ and rCQ entailment and inseparability between TBoxes](query-entailment-between-tboxes.md)
- [The rectangle tiling problem](rectangle-tiling-problem.md)
- [Σ-CQ entailment of an ALC KB by an EL KB is undecidable](cq-entailment-of-alc-kbs-by-el-kbs.md)
- [Σ-CQ inseparability between EL and ALC KBs is undecidable](cq-inseparability-of-el-and-alc-kbs.md)
- [Σ-rCQ entailment and inseparability between EL and ALC KBs are undecidable](rooted-cq-entailment-and-inseparability.md)
- [Full signature CQ and rCQ entailment and inseparability between EL and ALC KBs are undecidable](full-signature-cq-entailment-and-inseparability.md)
- [CQ and rCQ entailment and inseparability between EL and ALC TBoxes are undecidable](tbox-cq-entailment-and-inseparability.md)

The proofs reduce the rectangle tiling problem. From a set of tile types they build an ALC knowledge base whose models encode candidate tilings row by row and an EL knowledge base that conjunctive queries describing these rows separate from it, and they use a characterization of conjunctive query entailment by finite partial homomorphisms between products of models. The inseparability and TBox versions modify these knowledge bases, and the full signature versions replace the concept names outside the signature by complex ALC concepts that no conjunctive query can mention.

By contrast, query entailment and inseparability between ALC knowledge bases are decidable and 2EXPTIME-complete for unions of conjunctive queries and for rooted unions of conjunctive queries. Between Horn-ALC TBoxes, conjunctive query inseparability is 2EXPTIME-complete and rooted conjunctive query inseparability is EXPTIME-complete. The conference version states the undecidability results for Horn-ALC knowledge bases and TBoxes in place of EL ones.

## Sources

E. Botoeva, C. Lutz, V. Ryzhikov, F. Wolter and M. Zakharyaschev, "Query inseparability for ALC ontologies", *Artificial Intelligence* 272, pp. 1–51, 2019, doi:[10.1016/j.artint.2018.09.003](https://doi.org/10.1016/j.artint.2018.09.003); read in the authors' [copy of the journal version](https://www.doc.ic.ac.uk/~ebotoeva/papers/blrwz-AIJ-19.pdf), which carries the journal pagination; its numbering agrees with [arXiv:1902.00014v1](https://arxiv.org/abs/1902.00014v1): the introduction, pp. 1–4 (Tables 1 and 2), the preliminaries, pp. 4–8, Definition 12, p. 8, Section 4, pp. 10–18 (the rectangle tiling problem and Theorems 20, 21, 22 and 24), and Section 6, pp. 28–30 (Definition 40 and Theorem 43).

E. Botoeva, C. Lutz, V. Ryzhikov, F. Wolter and M. Zakharyaschev, "Query-based entailment and inseparability for ALC ontologies", *Proceedings of the 25th International Joint Conference on Artificial Intelligence (IJCAI 2016)*, pp. 1001–1007, 2016, [proceedings PDF](https://www.ijcai.org/proceedings/2016/0146.pdf): Theorems 7 and 9, pp. 1003–1004; full version [arXiv:1604.04164v2](https://arxiv.org/abs/1604.04164v2).
