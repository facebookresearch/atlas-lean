# Finite-window consequence of local testability

For either variant and any alphabet,
there is a positive window size `n` such that two words agree on membership in `L` if they
have the same prefixes and suffixes of length less than `n` and the same contiguous factors
of length exactly `n`. This includes words shorter than `n` and also the empty word.
See Pin, §5.3, the scanner description.
