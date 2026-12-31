# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    No further Fibonacci reverse-and-add palindromes through index 300000

## Original statement

    Let $F(0)=0$, $F(1)=1$ and $F(k+2)=F(k+1)+F(k)$ for $k\ge0$. Write $R(x)$ for the integer obtained by reversing the decimal digits of $x$, discarding leading zeros and taking $R(0)=0$. Select a Fibonacci value $x=F(k)$ if $x+R(x)$ reads the same forwards and backwards in decimal. Count equal values only once.
    
    If a selected value $F(k)$ exceeds $12200160415121876738$, then $k>300000$. The claim does not assume such a value exists.

## Source or original work

    Amiram Eldar’s March 21, 2025 comment on Vincenzo Librandi’s OEIS A382082, retained in revision 39.

## Definitions and assumptions

    Use nonnegative integer indices and ordinary decimal notation. Include zero and count the value one only once. Test the sum after exactly one addition.
