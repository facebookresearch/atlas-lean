# Deterministic branching program lower bound for MKTP

Fix an efficient universal machine for symbol-output $\mathrm{KT}$. The minimum KT problem takes a string $x$ and a threshold $s$ and asks whether $\mathrm{KT}(x)\le s$. With $N$ the input length, any deterministic branching program computing MKTP has size

$$
\Omega\!\left(\frac{N^2}{(\log N)^2}\right).
$$

Size counts labeled edges, with no read-once or variable-order restriction.

## Proof idea

The proof fixes the threshold and uses $\Theta(n/\log n)$ blocks on the $n$ string bits. Each has $2^{\Omega(n)}$ distinct subfunctions. Substituting those counts into the deterministic Nečiporuk sum gives the lower bound. The paper identifies this rate as the best obtainable by the method. The [nondeterministic and parity bound](nondeterministic-and-parity-program-size-for-mktp.md) uses a different sum.

## Depends on

- [KT complexity and the minimum KT problem](../reductions-to-mcsp-and-mktp/kt-complexity-and-mktp.md)
- [Labeled-edge size of a branching program](branching-program-labeled-edge-size.md)

## Proof depends on

- [Nečiporuk’s subfunction bound for deterministic programs](neciporuk-deterministic-subfunction-bound.md)
- [Exponentially many subfunctions of threshold MKTP](exponentially-many-mktp-subfunctions.md)
- [Integer block parameters in the MKTP size bounds](integer-blocks-for-the-mktp-size-bounds.md)

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis and Yuichi Yoshida, [“One-Tape Turing Machine and Branching Program Lower Bounds for MCSP”](https://doi.org/10.4230/LIPIcs.STACS.2021.23), STACS 2021, Theorem 4 (first bound), §1.1.2 and §4, Definition 24 and Theorems 25–26.
- Journal version: [*Theory of Computing Systems*](https://doi.org/10.1007/s00224-022-10113-9).
