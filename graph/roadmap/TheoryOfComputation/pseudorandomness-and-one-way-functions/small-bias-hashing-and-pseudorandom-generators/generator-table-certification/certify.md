# Finite promise certification

Test every description in `P`, allowing repeats, at
rational midpoint `q` using `N>0` shared independent rows. For a yes instance every true
absolute gap is at most `q-η`; for a no instance at least one listed test has absolute gap
strictly over `q+η`, with `η>0`. The probability of the wrong verdict is at most
$2|P|\exp(-N\eta^2/2)$ and each batch records exactly $2N|P|$ test evaluations. No guarantee
is made between the two promises or about independence of errors across tests.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.10(1), pp. 274–275, asks for a randomized promise verifier. The finite error bound, paired draws and transcript cost are established here.
