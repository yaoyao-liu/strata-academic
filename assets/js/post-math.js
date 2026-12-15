// Kramdown preserves TeX inside these delimiters when converting Markdown.
renderMathInElement(document.getElementById("post-body"), {
  delimiters: [
    { left: "\\[", right: "\\]", display: true },
    { left: "\\(", right: "\\)", display: false }
  ],
  output: "mathml"
});
