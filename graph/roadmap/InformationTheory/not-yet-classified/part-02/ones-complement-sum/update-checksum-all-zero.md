# Update Checksum all zero

Starting from a list of 16-bit words, if replacing one word makes the entire list zero, the RFC 1624 update returns `0`, whereas recomputing the checksum returns `65535`.
