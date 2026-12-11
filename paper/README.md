# Preprint

[PDF](main.pdf) · [LaTeX source](main.tex) · [Source archive for arXiv](arxiv-source.tar.gz) · [Proof index](../docs/results.md)

The paper uses pdfLaTeX with standard TeX Live packages and Latin Modern fonts. On a machine with these installed, run `paper/build.sh` from the repository root. The script runs three passes without shell escape and checks for missing references, warnings and overfull boxes. The bibliography is part of the TeX file. The paper is licensed under [CC BY 4.0](LICENSE.md).

The submission archive contains only `main.tex` at its root. To recreate it with GNU tar and gzip, run the following command from this directory.

```sh
tar --format=ustar --mtime=@0 --owner=0 --group=0 --numeric-owner -cf - main.tex | gzip -n > arxiv-source.tar.gz
```
