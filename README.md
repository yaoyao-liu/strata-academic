# Bendeguz Borbely-Ipkovich

Build the site with `bundle install` and `bundle exec jekyll build`. Use
`bundle exec jekyll serve` to preview it locally.

## Mitty proofs and disproofs

Add each research note to `_mitty_results/<slug>.html` with a title, description, date and unique homepage anchor. Jekyll generates its article at `/mitty/<slug>/`. For a Lean result, set `lean_url` to a commit permalink in the Mitty GitHub repository. Link directly to the Lean file, or to the directory for a result with several proofs. The listing and article share this link. Omit it for results without a formalization.

## Cloudflare Pages

The personal site also supports Cloudflare Pages. Both hosts serve the same Jekyll build, including Mitty at `/mitty/`. The publishing branch is `master`.

For the first deployment, create the Pages project named in `wrangler.toml` with `master` as its production branch, run `bundle exec jekyll build`, then run `npx wrangler pages deploy _site --branch master`. For subsequent deployments from GitHub, set the repository secret `CLOUDFLARE_API_TOKEN` to a Cloudflare token with Pages Edit access and the Actions variable `CLOUDFLARE_ACCOUNT_ID` to the account ID. Run the Cloudflare Pages workflow once or push a change to `master`.
