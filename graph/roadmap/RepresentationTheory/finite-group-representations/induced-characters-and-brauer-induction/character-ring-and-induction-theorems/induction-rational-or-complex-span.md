# Rational and complex spanning tests for induced characters

Let $G$ be finite and $\mathcal H$ a family of subgroups of $G$. Form the set $S$ of characters $\operatorname{Ind}_H^G\psi$ with $H\in\mathcal H$ and $\psi$ an irreducible complex character of $H$. The condition that **every irreducible character of $G$** belongs to the rational span of $S$ is equivalent to the condition that every such character belongs to its complex span.

## Depends on

- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md)
- [Character of an isomorphism class](../../../../GroupTheory/characters-of-finite-groups/burnside-s-p-a-q-b-theorem/char-fun.md)
- [Induced class function](../../../../GroupTheory/characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/induced-class-function.md)
- [The space of class functions](../../../../GroupTheory/characters-of-finite-groups/irreducible-characters-and-class-functions/class-functions.md)

## Proof depends on

- [Irreducible characters are linearly independent](../../../../GroupTheory/characters-of-finite-groups/irreducible-characters-and-class-functions/linear-independent-irr-characters.md)
- [Virtual representations and their characters](virtual-characters.md)

## Expansion

- Prove that for any finite group $K$, the irreducible complex characters of $K$ are linearly independent over $\mathbb{C}$ ([Irreducible characters are linearly independent](../../../../GroupTheory/characters-of-finite-groups/irreducible-characters-and-class-functions/linear-independent-irr-characters.md)).
- Prove that for any subgroup $H \le G$ and any irreducible complex character $\psi$ of $H$, the induced character $\operatorname{Ind}_H^G \psi$ belongs to the virtual character group $R(G)$ (stated without proof in Duncan, 2023, Section 10, p. 17).
- Define the summed induction map $\Sigma_{\mathcal{H}}\operatorname{Ind} : \bigoplus_{H \in \mathcal{H}} R(H) \to R(G)$ by $(\chi_H)_{H \in \mathcal{H}} \mapsto \sum_{H \in \mathcal{H}} \operatorname{Ind}_H^G \chi_H$ (Duncan, 2023, Section 10, p. 17).
- Prove that identifying $\mathbb{Q} \otimes_{\mathbb{Z}} R(G)$ and $\mathbb{C} \otimes_{\mathbb{Z}} R(G)$ with the $\mathbb{Q}$- and $\mathbb{C}$-spans of the irreducible complex characters of $G$ inside the space of complex class functions, the image of $\mathbb{Q} \otimes_{\mathbb{Z}} \Sigma_{\mathcal{H}}\operatorname{Ind}$ is $\operatorname{span}_{\mathbb{Q}}(S)$ and the image of $\mathbb{C} \otimes_{\mathbb{Z}} \Sigma_{\mathcal{H}}\operatorname{Ind}$ is $\operatorname{span}_{\mathbb{C}}(S)$ (not covered in Duncan, 2023, Section 10, proof of Theorem 10.1, p. 18).
- Prove that a $\mathbb{Q}$-linear map $T : V \to W$ between finite-dimensional $\mathbb{Q}$-vector spaces is surjective if its complexification $\operatorname{id}_{\mathbb{C}} \otimes_{\mathbb{Q}} T : \mathbb{C} \otimes_{\mathbb{Q}} V \to \mathbb{C} \otimes_{\mathbb{Q}} W$ is surjective (used without proof in Duncan, 2023, Section 10, proof of Theorem 10.1, p. 18).

## Sources

Source: Chuangxun Cheng, [*A character theory for projective representations of finite groups*](http://maths.nju.edu.cn/~ccheng/Writings/preps-notes.pdf), author’s long version (PDF SHA-256 `1140cef7e8c1581f3f7a6c713fdb807d62ad426029ceaa7da631f9979b916b1c`), §6.1, p. 30, and §6.3, proof of Theorem 6.6, final paragraph, p. 33: the rational and complex scalar extensions of summed induction for a family of subgroups. Here the multiplier is trivial.

Source: Mendel Keller, *Artin’s theorem*, 7 December 2018, §2.4, Definition 8 and §3.1, proof of Theorem 11, p. 3.

Source: Alexander Duncan, [*Induced Representations*](https://duncan.math.sc.edu/s23/math742/notes/induction.pdf), MATH 742, 27 February 2023, §10, proof of Theorem 10.1, pp. 17–18, for this scalar-extension argument in the cyclic-family case.

Source: J.-P. Serre, [*Linear Representations of Finite Groups*, Chapter 9 (publisher’s open preview)](https://page-one.springer.com/pdf/preview/10.1007/978-1-4684-9458-7_9), §9.1, pp. 68–69, for the irreducible-character basis of the virtual character ring and scalar extension of induction.
