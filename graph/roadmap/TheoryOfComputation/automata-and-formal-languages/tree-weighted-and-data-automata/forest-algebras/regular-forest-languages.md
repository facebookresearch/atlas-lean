# Regular forest languages

The regular forest languages are the forest languages that monadic second-order logic over forests defines.

Over a finite alphabet $A$, call a forest language $L \subseteq H_A$ *regular* when it is [MSO-definable](monadic-second-order-logic-over-forests.md): $L = L_\varphi$ for a sentence $\varphi$ of monadic second-order logic over forests, which has the letter predicates, the ancestor relation and the order of siblings.

## Remarks

The source's claims beyond the statement above. The sources define regularity through automata and state its agreement with this logic:

The cited unranked ordered automata accept exactly the MSO languages, using transitions for arbitrarily many children and a test on the root sequence. See Bojańczyk, Segoufin and Straubing, §2 (regular forest languages and logic), citing Comon et al., *Tree automata techniques and applications*, Chapter 8; and Bojańczyk, Straubing and Walukiewicz, §3, opening paragraph, citing Bojańczyk and Walukiewicz, *Forest algebras*.

## Depends on

- [Monadic second-order logic over forests](monadic-second-order-logic-over-forests.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, L. Segoufin and H. Straubing, "Piecewise testable tree languages", *Logical Methods in Computer Science* 8(3:26), 2012, [doi:10.2168/LMCS-8(3:26)2012](https://doi.org/10.2168/LMCS-8%283%3A26%292012), published journal edition: Section 2, paragraphs "Regular forest languages" and "Logic" (regular languages are those definable in MSO with the ancestor and sibling orders).
- M. Bojańczyk, H. Straubing and I. Walukiewicz, "Wreath products of forest algebras, with applications to tree logics", *Logical Methods in Computer Science* 8(3:19), 2012, [doi:10.2168/LMCS-8(3:19)2012](https://doi.org/10.2168/LMCS-8%283%3A19%292012), published journal edition: Section 3, opening paragraph (regular forest languages by automata, and their agreement with monadic second-order logic).
