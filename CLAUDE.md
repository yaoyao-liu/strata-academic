# Repository guide

This Jekyll site is served by GitHub Pages. Build with `bundle exec jekyll build`
and preview with `bundle exec jekyll serve`. Jekyll writes the generated site
to `_site/`.

- `_config.yml` holds personal information, social links and blog settings.
- `index.md` contains the bio, projects and competitions. Its homepage layout
  adds the landscape photograph.
- `_layouts/default.html` contains the shared navigation and contact footer.
- `assets/css/style.scss` styles the site. Leave the vendored original
  Strata assets under `assets/original/` intact.
