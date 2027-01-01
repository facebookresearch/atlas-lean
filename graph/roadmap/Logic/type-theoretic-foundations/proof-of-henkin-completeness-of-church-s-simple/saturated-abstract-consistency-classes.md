# Saturated abstract consistency classes

An abstract consistency class is a family of sets of sentences that is closed under subsets and under the ways a consistent set can be extended by analysing its sentences; for the extensional calculus it also handles negated Leibniz equations at function and truth-value types, and it is saturated when every set in it can be extended by each sentence or by its negation.

**Notation.** Let $\Sigma$ be a [higher-order signature](../church-s-simple-type-theory/higher-order-signatures-and-sentences.md). $\mathrm{cwff}_\alpha$ is the set of closed formulae of type $\alpha$, so $\mathrm{cwff}_o$ is the set of sentences, and $\Phi * A$ is $\Phi \cup \{A\}$. A proposition is *atomic* if its β-normal form is not of the form $\neg A$, $A \vee B$ or $\Pi^\alpha C$. $\doteq$ is [Leibniz equality](../church-s-simple-type-theory/leibniz-equality-in-higher-order-logic.md).

**Properties.** Let $\Gamma$ be a class of sets of sentences. For all $\Phi \in \Gamma$, all types $\alpha$ and $\beta$, all $A, B \in \mathrm{cwff}_o$, $F \in \mathrm{cwff}_{\alpha \to o}$ and $G, H \in \mathrm{cwff}_{\alpha \to \beta}$, consider:

- ($\nabla_c$) if $A$ is atomic, then $A \notin \Phi$ or $\neg A \notin \Phi$;
- ($\nabla_\neg$) if $\neg\neg A \in \Phi$, then $\Phi * A \in \Gamma$;
- ($\nabla_\beta$) if $A \equiv_\beta B$ and $A \in \Phi$, then $\Phi * B \in \Gamma$;
- ($\nabla_\vee$) if $A \vee B \in \Phi$, then $\Phi * A \in \Gamma$ or $\Phi * B \in \Gamma$;
- ($\nabla_\wedge$) if $\neg(A \vee B) \in \Phi$, then $\Phi * \neg A * \neg B \in \Gamma$;
- ($\nabla_\forall$) if $\Pi^\alpha F \in \Phi$, then $\Phi * F W \in \Gamma$ for every $W \in \mathrm{cwff}_\alpha$;
- ($\nabla_\exists$) if $\neg \Pi^\alpha F \in \Phi$, then $\Phi * \neg(F w) \in \Gamma$ for every parameter $w \in \Sigma_\alpha$ that occurs in no sentence of $\Phi$;
- ($\nabla_{\mathfrak f}$) if $\neg(G \doteq^{\alpha \to \beta} H) \in \Phi$, then $\Phi * \neg(G w \doteq^\beta H w) \in \Gamma$ for every parameter $w \in \Sigma_\alpha$ that occurs in no sentence of $\Phi$;
- ($\nabla_{\mathfrak b}$) if $\neg(A \doteq^o B) \in \Phi$, then $\Phi * A * \neg B \in \Gamma$ or $\Phi * \neg A * B \in \Gamma$;
- ($\nabla_{sat}$) $\Phi * A \in \Gamma$ or $\Phi * \neg A \in \Gamma$.

**Definition.** $\Gamma$ is *closed under subsets* if $\Psi \in \Gamma$ whenever $\Psi \subseteq \Phi$ and $\Phi \in \Gamma$. An *abstract consistency class* is a class of sets of $\Sigma$-sentences that is closed under subsets and has properties $\nabla_c$, $\nabla_\neg$, $\nabla_\beta$, $\nabla_\vee$, $\nabla_\wedge$, $\nabla_\forall$ and $\nabla_\exists$. $\mathfrak{Acc}_{\beta\mathfrak{fb}}$ is the collection of abstract consistency classes that also have $\nabla_{\mathfrak f}$ and $\nabla_{\mathfrak b}$. An abstract consistency class is *saturated* if it has $\nabla_{sat}$.

## Depends on

- [Higher-order signatures and sentences](../church-s-simple-type-theory/higher-order-signatures-and-sentences.md)
- [Leibniz equality in higher-order logic](../church-s-simple-type-theory/leibniz-equality-in-higher-order-logic.md)

## Proof depends on

None.

## Sources

- C. Benzmüller, C. E. Brown and M. Kohlhase, "Higher-order semantics and extensionality", *Journal of Symbolic Logic* 69(4) (2004), 1027–1088, <https://doi.org/10.2178/jsl/1102022211>, read in the copy on the third author's page, <https://kwarc.info/people/mkohlhase/papers/jslbbk04.pdf>: Section 2.2 (p. 1030, atomic formulae), Definition 6.1 (p. 1064, closure under subsets), Notation 6.4 and Definition 6.5 (p. 1065, the properties), Definition 6.7 (pp. 1065–1066, abstract consistency classes and the collections named by indices; primitive equality is not in the signature here) and Definition 6.13 (p. 1067, saturation).
