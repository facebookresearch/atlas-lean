# Exact Walsh coefficients and arithmetic count of the butterfly transform

For every integer table on $n$ input bits, the counted transform uses exactly $n2^n$
additions and subtractions in total. At each binary mask it returns the sum of the input
values multiplied by the mask parity, with a factor of minus one for each position where
both the input and mask are true. Dividing each returned sum by $2^n$ yields its uniform
Fourier coefficient. The count does not model indexing, storage or elapsed time.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 1.12(a–d), pp. 36–37, asks for the coefficient interpretation and an algorithm using $n2^n$ additions and subtractions. The correctness and exact operation count of the given integer implementation are proved here.
