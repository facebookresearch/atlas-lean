# Existence of recursively inseparable recursively enumerable sets

Let $(\varphi_e)_{e \in \mathbb{N}}$ be the [standard enumeration](../../../../../TheoryOfComputation/degrees-and-hierarchies/productive-creative-simple-and-immune-sets/enum-re.md) of the unary partial recursive functions $\mathbb{N} \rightharpoonup \mathbb{N}$, and define

$$
K_0 = \{e \in \mathbb{N} : \varphi_e(e) \downarrow = 0\}, \qquad K_1 = \{e \in \mathbb{N} : \varphi_e(e) \downarrow = 1\}.
$$

Then $K_0$ and $K_1$ are disjoint, both are [recognizable by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md) (recursively enumerable), and they are [recursively inseparable](../../recursively-inseparable.md): there is no set $R \subseteq \mathbb{N}$ [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) such that $K_0 \subseteq R$ and $K_1 \cap R = \varnothing$.

## Remarks

The source's claims beyond the statement above. Miller writes the standard enumeration of unary partial recursive functions as $(\psi_e)_{e \in \omega}$ and states Example 8.1 (pp. 23–24) for $K_0 = \{e : \psi_e(e) \downarrow = 0\}$ and $K_1 = \{e : \psi_e(e) \downarrow = 1\}$, noting also that $K_0$ and $K_1$ cannot be separated by disjoint $\Pi^0_1$ sets (p. 24). The page reads recursive sets and recursively enumerable sets through multi-stack machine decidability and recognizability.

## Depends on

- [Standard enumeration of the recursively enumerable sets](../../../../../TheoryOfComputation/degrees-and-hierarchies/productive-creative-simple-and-immune-sets/enum-re.md)
- [Recognizability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recursively Inseparable](../../recursively-inseparable.md)

## Proof depends on

- [Multi-stack decidable predicates are exactly the computable predicates](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [A set is decidable iff its characteristic function is partial recursive](../../../../../TheoryOfComputation/degrees-and-hierarchies/turing-reducibility/computable-pred-iff-partrec-char-fun.md)

## Related results

The pair $(K_0,K_1)$ above is explicit. For the existence of such a pair alone, see [Existence of a recursively inseparable enumerable pair](../../essentially-undecidable-theories/recursively-inseparable-enumerable-pairs.md).

## Sources

- A. W. Miller, *Lecture Notes in Recursion Theory*, University of Wisconsin, 3 December 2008, <https://people.math.wisc.edu/~awmille1/old/m773-07/recthy.pdf>: Section 8, Example 8.1, pp. 23–24.
