# Nondeterministic and parity branching program lower bound for MKTP

Fix an efficient universal machine for symbol-output $\mathrm{KT}$. On input $(x,s)$ the minimum KT problem asks whether $\mathrm{KT}(x)\le s$. With $N$ the input length, every nondeterministic or parity branching program computing MKTP has size

$$
\Omega\!\left(\frac{N^{3/2}}{\log N}\right).
$$

Size counts labeled edges. Nondeterministic acceptance means at least one input-consistent accepting path; parity acceptance means an odd number of such paths.

## Proof idea

After the threshold is fixed, there are $\Theta(n/\log n)$ blocks on the $n$ string bits, each with $2^{\Omega(n)}$ subfunctions. The nondeterministic and parity version of Nečiporuk’s method sums the square roots of the logarithms of these counts. The paper identifies the resulting rate as optimal for this method.

## Depends on

- [KT complexity and the minimum KT problem](../reductions-to-mcsp-and-mktp/kt-complexity-and-mktp.md)
- [Labeled-edge size of a branching program](branching-program-labeled-edge-size.md)

## Proof depends on

- [Nečiporuk’s subfunction bound for nondeterministic and parity programs](neciporuk-nondeterministic-subfunction-bound.md)
- [Exponentially many subfunctions of threshold MKTP](exponentially-many-mktp-subfunctions.md)
- [Integer block parameters in the MKTP size bounds](integer-blocks-for-the-mktp-size-bounds.md)

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis and Yuichi Yoshida, [“One-Tape Turing Machine and Branching Program Lower Bounds for MCSP”](https://doi.org/10.4230/LIPIcs.STACS.2021.23), STACS 2021, Theorem 4 (second bound), §1.1.2 and §4, Definition 24 and Theorems 25–26.
