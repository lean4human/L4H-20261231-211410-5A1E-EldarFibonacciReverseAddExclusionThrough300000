# No further Fibonacci reverse-and-add palindromes through index 300000

## Original statement

Let $F(0)=0$, $F(1)=1$ and $F(k+2)=F(k+1)+F(k)$ for $k\ge0$. Write $R(x)$ for the integer obtained by reversing the decimal digits of $x$, discarding leading zeros and taking $R(0)=0$. Select a Fibonacci value $x=F(k)$ if $x+R(x)$ reads the same forwards and backwards in decimal. Count equal values only once.

If a selected value $F(k)$ exceeds $12200160415121876738$, then $k>300000$. The claim does not assume such a value exists.

## Source or original work

Amiram Eldar’s March 21, 2025 comment on Vincenzo Librandi’s OEIS A382082, retained in revision 39.

## Definitions and assumptions

Use nonnegative integer indices and ordinary decimal notation. Include zero and count the value one only once. Test the sum after exactly one addition.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Fibonacci numbers that give a palindrome after one reverse and add step

https://raw.githubusercontent.com/oeis/oeisdata/9b59c758280f870fb681f548fc4827e5ee2fc91c/seq/A382/A382082.seq

Paper 6b3696471f164a381c97929a / 3 / root

SHA-256: a296cd9b1c0e4060c30f78718a8f642718399a5320ce93bedf1e53385c60c9df

Vincenzo Librandi, OEIS A382082, revision thirty nine, lines two through six, last printed value and Amiram Eldar's comment on line six.

%C A382082 The next term, F(k), has k > 3*10^5, if it exists. - _Amiram Eldar_, Mar 21 2025
