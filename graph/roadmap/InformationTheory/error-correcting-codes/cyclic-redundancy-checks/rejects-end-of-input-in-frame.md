# End of input during a frame

After any prefix, input that stops after a `start` and
some body bits, with no closing `endTok`, is rejected, even when those bits form a complete
zero-remainder body of length `l + r`.
