# Integer block parameters in the MKTP size bounds

The subfunction argument takes $n=mv$ string bits in $m$ consecutive blocks of equal integer length $v$ and sets $v=4c\log_2 n+4$. The target size bounds concern programs for MKTP as a function of input length, with the threshold supplied as part of the input.

An expansion should account for the choice of integer block lengths, any positions outside full blocks, and the relation between the hard fixed-threshold inputs and the input lengths in the two size bounds. It should keep the block-count and threshold estimates in the range needed by the application.

## Depends on

- [KT complexity and the minimum KT problem](../reductions-to-mcsp-and-mktp/kt-complexity-and-mktp.md)
- [Number of subfunctions on a block](block-subfunction-count.md)

## Proof depends on

- [Exponentially many subfunctions of threshold MKTP](exponentially-many-mktp-subfunctions.md)

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis and Yuichi Yoshida, [“One-Tape Turing Machine and Branching Program Lower Bounds for MCSP”](https://doi.org/10.4230/LIPIcs.STACS.2021.23), STACS 2021, §1.1.2, Theorem 4; §4, setup before Theorem 25 and proof of Theorem 26.
