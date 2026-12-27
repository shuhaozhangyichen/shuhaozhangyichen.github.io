# Shuhao Zhang · 张书豪

Simple bilingual academic website, published by GitHub Pages at https://shuhaozhangyichen.github.io/.

The site contains English and Chinese home, research, talks, and about pages. Each language is rendered in static HTML and has a separate URL. No external fonts, analytics, or JavaScript framework are required.

## Update content

Edit `data/site.json`, then run:

```sh
python3 scripts/build.py
```

The generator uses only the Python standard library. Commit both the source data and the generated HTML, sitemap, and robots file. GitHub Pages serves the committed files directly from `main`; it does not run the generator.

Keep the paper array in the intended order: published papers first, followed by preprints. Set `selected: true` only for preprints that should appear in the selected list. Unselected preprints remain in the source data and are not rendered. The first three selected preprints appear on both home pages. Supply English and Chinese abstracts in `abstract_html.en` and `abstract_html.zh` for every displayed paper. Use inline HTML for mathematical notation. The optional `formalization_note` follows the abstract. All author orders, publication details, and external links are stored in the data file. Update `updated` only when the site changes. The shared design is in `styles.css`.

## Preview

```sh
python3 -m http.server 8000
```

Open the site at the server root. English pages are `/`, `/research/`, `/talks/`, and `/about/`; Chinese equivalents start with `/zh/`.

## Search and compatibility

The pages include distinct titles and descriptions, self-referencing canonical URLs, reciprocal English/Chinese language alternatives, and profile structured data on both home pages. `sitemap.xml` lists the eight bilingual content pages and local article landing pages; `robots.txt` permits crawling. The article pages `papers/linear-pointwise-averages.html` and `papers/multiplication_orbits.html` are maintained as static HTML next to the PDFs. Each provides the full abstract and Google Scholar citation metadata. When changing the paper, keep the abstract, title, date and PDF link in sync. The generator adds local HTML article URLs from the selected paper records to the sitemap. These files support discovery and interpretation but do not guarantee search indexing or ranking.

The small `main.js` preserves links to sections of the previous one-page site. It only redirects known old hash URLs to the corresponding new page; language selection uses ordinary links.

For an eventual domain change, update `base_url` in `data/site.json`, regenerate the pages, and configure the new domain and appropriate redirects before changing public profile links.
